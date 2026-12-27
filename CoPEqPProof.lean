/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Proof of `ComplexityTheory.coP_eq_P`: deterministic polynomial-time (`P`) is closed
under complementation (`{ L | Lᶜ ∈ P } = P`).
-/
module

public import UpstreamDefs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace ComplexityTheory

open Computability Turing

section NegateTM2

/-- Lift an internal `TM2.Stmt` of `tm` to a machine with label type `Option tm.Λ`
and state type `tm.σ × Bool`, routing every original `halt` into the post-processing
label `none : Option tm.Λ`. -/
def liftStmt (tm : FinTM2) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ →
    Turing.TM2.Stmt tm.Γ (Option tm.Λ) (tm.σ × Bool)
  | .push k f q => .push k (fun s => f s.1) (liftStmt tm q)
  | .peek k f q => .peek k (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .pop k f q => .pop k (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftStmt tm q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt tm q₁) (liftStmt tm q₂)
  | .goto f => .goto (fun s => some (f s.1))
  | .halt => .goto (fun _ => none)

/-- Single-step output-inversion statement on output stack `tm.k₁`:
pops the top output symbol `g`, stores `!(eOut g)` in the auxiliary `Bool` register,
pushes `eOut.invFun (!(eOut g))` back onto `tm.k₁`, resets the auxiliary `Bool` register
to `false` (restoring `initialState`), and halts. -/
def flipOutputStmt (tm : FinTM2) (eOut : tm.Γ tm.k₁ ≃ Bool) :
    Turing.TM2.Stmt tm.Γ (Option tm.Λ) (tm.σ × Bool) :=
  .pop tm.k₁
    (fun s o =>
      (s.1,
        match o with
        | some g => !(eOut g)
        | none => false))
    (.push tm.k₁ (fun s => eOut.invFun s.2)
      (.load (fun s => (s.1, false))
        .halt))

/-- Bundled `FinTM2` obtained from `tm` by appending one output-negation step on stack `tm.k₁`. -/
def tmNeg (tm : FinTM2) (eOut : tm.Γ tm.k₁ ≃ Bool) : FinTM2 :=
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin
  { K := tm.K
    kDecidableEq := tm.kDecidableEq
    kFin := tm.kFin
    k₀ := tm.k₀
    k₁ := tm.k₁
    Γ := tm.Γ
    Λ := Option tm.Λ
    main := some tm.main
    σ := tm.σ × Bool
    initialState := (tm.initialState, false)
    Γk₀Fin := tm.Γk₀Fin
    m := fun
      | some l => liftStmt tm (tm.m l)
      | none => flipOutputStmt tm eOut }

/-- Embed a `tm`-configuration into `(tmNeg tm eOut).Cfg`. Notice that a running label
`some l` maps to `some (some l)` while a halted `tm`-configuration (`l = none`) maps to
the post-processing label `some none`. -/
def liftCfg (tm : FinTM2) (eOut : tm.Γ tm.k₁ ≃ Bool) (c : tm.Cfg) :
    (tmNeg tm eOut).Cfg where
  l := some c.l
  var := (c.var, false)
  stk := c.stk

private lemma stepAux_liftStmt (tm : FinTM2) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    @Turing.TM2.stepAux tm.K tm.Γ (Option tm.Λ) (tm.σ × Bool) tm.kDecidableEq
      (liftStmt tm q) (v, false) S =
      liftCfg tm eOut
        (@Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simpa [liftStmt] using ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simpa [liftStmt] using ih (f v (S k).head?) S
  | pop k f q ih =>
    simpa [liftStmt] using ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    simpa [liftStmt] using ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp [liftStmt, Turing.TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma iterate_flip_bind_none {α : Type*} (g : α → Option α) (n : ℕ) :
    (flip bind g)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma iterate_step_liftCfg (tm : FinTM2) (eOut : tm.Γ tm.k₁ ≃ Bool) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      (flip bind (tmNeg tm eOut).step)^[n] (some (liftCfg tm eOut c)) =
        some (liftCfg tm eOut c') := by
  intro n
  induction n with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      change (flip bind tm.step)^[n] none = some c' at h
      rw [iterate_flip_bind_none] at h
      cases h
    | some l₀ =>
      have h1 :
          (flip bind tm.step) (some ({ l := some l₀, var := v, stk := S } : tm.Cfg)) =
            some (@Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq (tm.m l₀) v S) := rfl
      have h2 :
          (flip bind (tmNeg tm eOut).step)
              (some (liftCfg tm eOut ({ l := some l₀, var := v, stk := S } : tm.Cfg))) =
            some (liftCfg tm eOut
              (@Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq (tm.m l₀) v S)) := by
        change some (@Turing.TM2.stepAux tm.K tm.Γ (Option tm.Λ) (tm.σ × Bool) tm.kDecidableEq
          (liftStmt tm (tm.m l₀)) (v, false) S) = _
        rw [stepAux_liftStmt tm eOut]
        rfl
      rw [h1] at h
      rw [h2]
      exact ih _ c' h

private lemma step_liftCfg_haltList (tm : FinTM2) (eOut : tm.Γ tm.k₁ ≃ Bool) (b : Bool) :
    (tmNeg tm eOut).step (liftCfg tm eOut (haltList tm [eOut.invFun b])) =
      some (haltList (tmNeg tm eOut) [eOut.invFun (!b)]) := by
  let S₀ : ∀ k, List (tm.Γ k) := (haltList tm [eOut.invFun b]).stk
  have hS₀_k₁ : S₀ tm.k₁ = [eOut.invFun b] := by
    dsimp [S₀, haltList]
    cases tm.kDecidableEq tm.k₁ tm.k₁ with
    | isFalse h => exact False.elim (h rfl)
    | isTrue h => cases h; rfl
  have he : eOut (eOut.invFun b) = b := eOut.apply_symm_apply b
  change some (@Turing.TM2.stepAux tm.K tm.Γ (Option tm.Λ) (tm.σ × Bool) tm.kDecidableEq
    (flipOutputStmt tm eOut) (tm.initialState, false) S₀) =
    some (haltList (tmNeg tm eOut) [eOut.invFun (!b)])
  dsimp [flipOutputStmt]
  simp only [Turing.TM2.stepAux, hS₀_k₁, List.head?_cons, List.tail_cons, he]
  apply congrArg some
  refine congrArg
    (fun stk => ({ l := none, var := (tm.initialState, false), stk := stk } : (tmNeg tm eOut).Cfg))
    (funext fun k => ?_)
  by_cases hk : k = tm.k₁
  · subst hk
    rw [Function.update_self, Function.update_self]
    dsimp [haltList, tmNeg]
    simp only [↓reduceDIte]
    rfl
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    dsimp [S₀, haltList, tmNeg]
    simp only [hk, ↓reduceDIte]

end NegateTM2

private lemma bool_compl_eq_not (b : Bool) : bᶜ = !b := by
  cases b <;> rfl

/-- Deterministic polynomial time `P` is closed under Boolean complementation. -/
theorem compl_mem_P {L : DecisionProblem} (hL : L ∈ P) : Lᶜ ∈ P := by
  rcases hL with ⟨M⟩
  let ea := BitstringEncoding.toEncoding (α := List Bool)
  refine ⟨{
    tm := tmNeg M.tm M.outputAlphabet
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time + 1
    outputsFun := fun a => ?_
  }⟩
  have hOut := M.outputsFun a
  have hInit :
      initList (tmNeg M.tm M.outputAlphabet) (List.map M.inputAlphabet.invFun (ea.encode a)) =
        liftCfg M.tm M.outputAlphabet
          (initList M.tm (List.map M.inputAlphabet.invFun (ea.encode a))) := rfl
  have hSim :
      (flip bind (tmNeg M.tm M.outputAlphabet).step)^[hOut.steps]
        (some (initList (tmNeg M.tm M.outputAlphabet)
          (List.map M.inputAlphabet.invFun (ea.encode a)))) =
      some (liftCfg M.tm M.outputAlphabet
        (haltList M.tm [M.outputAlphabet.invFun (L a)])) := by
    rw [hInit]
    exact iterate_step_liftCfg M.tm M.outputAlphabet hOut.steps _ _ hOut.evals_in_steps
  have hFinal :
      (flip bind (tmNeg M.tm M.outputAlphabet).step)^[hOut.steps + 1]
        (some (initList (tmNeg M.tm M.outputAlphabet)
          (List.map M.inputAlphabet.invFun (ea.encode a)))) =
      some (haltList (tmNeg M.tm M.outputAlphabet)
        [M.outputAlphabet.invFun ((Lᶜ) a)]) := by
    rw [Function.iterate_succ_apply', hSim]
    change (tmNeg M.tm M.outputAlphabet).step
      (liftCfg M.tm M.outputAlphabet (haltList M.tm [M.outputAlphabet.invFun (L a)])) = _
    have hc : (Lᶜ) a = !(L a) := bool_compl_eq_not (L a)
    rw [hc]
    exact step_liftCfg_haltList M.tm M.outputAlphabet (L a)
  exact
    { steps := hOut.steps + 1
      evals_in_steps := hFinal
      steps_le_m := by
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        exact Nat.add_le_add_right hOut.steps_le_m 1 }

/-- `coP = P`: the class of decision problems whose complements belong to `P` equals `P`. -/
theorem coP_eq_P :
    { L | Lᶜ ∈ P } = P := by
  ext L
  change Lᶜ ∈ P ↔ L ∈ P
  constructor
  · intro hLc
    have hLcc : (Lᶜ)ᶜ ∈ P := compl_mem_P hLc
    rwa [compl_compl] at hLcc
  · exact compl_mem_P

/-- Downstream corollary: if `P ⊆ NP`, then `P ⊆ coNP`. -/
theorem P_subset_coNP_of_P_subset_NP (h : P ⊆ NP) : P ⊆ coNP := by
  intro L hL
  exact h (compl_mem_P hL)

end ComplexityTheory
