/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Proof of `StableFieldConjecture.isStableRing_of_isAlgClosed`: every algebraically closed
field `K` is model-theoretically stable in `FirstOrder.Language.ring`.

Proof architecture (zero quantifier elimination required):
1. Encode existence of an `n`-element half-graph for `φ : Language.ring.Formula (Fin m ⊕ Fin k)`
   as a `Language.ring.Sentence`, and transfer stability from `K : Type u` to a `Type 0`
   algebraically closed field `K₀` of characteristic `p = ringChar K` via
   `FirstOrder.Field.ACF_isComplete`.
2. Assuming `¬ φ.IsStableIn K₀`, apply `Theory.isSatisfiable_iff_isFinitelySatisfiable`
   (Compactness) to `Theory.ACF p` expanded by `Type 0` constants `c_r` (`r : ℝ`) and
   `d_q` (`q : ℚ`) asserting `φ(c_r, d_q)` for `r ≤ q` and `¬ φ(c_r, d_q)` for `q < r`
   (using `Finset.orderIsoOfFin` on any finite set of reals to embed into `K₀`'s half-graphs).
3. Density of `ℚ` in `ℝ` forces `r ↦ c_r` to be injective on `ℝ`, so the `Type 0` ACF model
   `M` satisfies `ℵ₀ < #M`.
4. Over the countable subring `R₀ = Algebra.adjoin ℤ {d_q(j)}`, choose a transcendence basis
   `hv : IsTranscendenceBasis R₀ v` (`#ι = #M > ℵ₀`, hence `Infinite ι`) and a fixed
   countably infinite subset `S₀ = Set.range (Infinite.natEmbedding ι)`.
5. For each `r : ℝ`, move the finite transcendence-basis support `F_r` of `c_r` into `S₀`
   via a finitely supported permutation `e_r : ι ≃ ι` and lift `e_r` to an `R₀`-fixing
   ring automorphism `σ_r : M ≃+* M` (`IsAlgClosure.equivOfEquiv`).
6. Every `σ_r` fixes all `d_q` and preserves `Language.ring` formulas, so
   `r ↦ fun i => σ_r (c_r i)` injects uncountable `ℝ` into the countable type
   `Fin m → { x : M // IsAlgebraic A₀ x }` over `A₀ = Algebra.adjoin R₀ (v '' S₀)`,
   contradicting `Uncountable ℝ`.
-/
module

public import UpstreamDefs
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

namespace StableFieldConjecture

open Cardinal FirstOrder FirstOrder.Language Polynomial

section SentenceTransfer

private abbrev HGVar (n m k : ℕ) : Type :=
  (Fin n × Fin m) ⊕ (Fin n × Fin k)

private def conjList {L : Language} {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | ψ :: rest => ψ ⊓ conjList rest

private lemma realize_conjList {L : Language} {M : Type*} [L.Structure M] {α : Type*}
    (fs : List (L.Formula α)) (v : α → M) :
    (conjList fs).Realize v ↔ ∀ ψ ∈ fs, ψ.Realize v := by
  induction fs with
  | nil => simp [conjList]
  | cons ψ rest ih =>
    simp only [conjList, Formula.realize_inf, ih, List.mem_cons, forall_eq_or_imp]

private def pairHalfGraphFormula {m k : ℕ} (φ : Language.ring.Formula (Fin m ⊕ Fin k))
    (n : ℕ) (p : Fin n × Fin n) : Language.ring.Formula (HGVar n m k) :=
  let atom : Language.ring.Formula (HGVar n m k) :=
    φ.relabel (Sum.elim (fun r => Sum.inl (p.1, r)) (fun s => Sum.inr (p.2, s)))
  if p.1 ≤ p.2 then atom else atom.not

private lemma realize_pairHalfGraphFormula {M : Type*} [Language.ring.Structure M]
    {m k : ℕ} (φ : Language.ring.Formula (Fin m ⊕ Fin k)) (n : ℕ) (p : Fin n × Fin n)
    (v : HGVar n m k → M) :
    (pairHalfGraphFormula φ n p).Realize v ↔
      (φ.Realize (Sum.elim (fun r => v (Sum.inl (p.1, r))) (fun s => v (Sum.inr (p.2, s)))) ↔
        p.1 ≤ p.2) := by
  dsimp [pairHalfGraphFormula]
  have hcomp :
      v ∘ Sum.elim (fun r => Sum.inl (p.1, r)) (fun s => Sum.inr (p.2, s)) =
        Sum.elim (fun r => v (Sum.inl (p.1, r))) (fun s => v (Sum.inr (p.2, s))) := by
    ext x
    cases x <;> rfl
  split
  · next h =>
    simp only [Formula.realize_relabel, hcomp]
    exact ⟨fun hp => ⟨fun _ => h, fun _ => hp⟩, fun hiff => hiff.2 h⟩
  · next h =>
    simp only [Formula.realize_not, Formula.realize_relabel, hcomp]
    exact ⟨fun hn => ⟨fun hp => False.elim (hn hp), fun hle => False.elim (h hle)⟩,
      fun hiff hp => h (hiff.1 hp)⟩

private noncomputable def halfGraphSentence {m k : ℕ}
    (φ : Language.ring.Formula (Fin m ⊕ Fin k)) (n : ℕ) : Language.ring.Sentence :=
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))
  let body : Language.ring.Formula (HGVar n m k) :=
    conjList (pairs.map (pairHalfGraphFormula φ n))
  let ev : HGVar n m k ≃ Fin (Fintype.card (HGVar n m k)) := Fintype.equivFin (HGVar n m k)
  let bbody : Language.ring.BoundedFormula Empty (Fintype.card (HGVar n m k)) :=
    BoundedFormula.relabel Sum.inr (BoundedFormula.relabelEquiv ev body)
  bbody.exs

private lemma realize_halfGraphSentence {M : Type*} [Language.ring.Structure M]
    {m k : ℕ} (φ : Language.ring.Formula (Fin m ⊕ Fin k)) (n : ℕ) :
    M ⊨ halfGraphSentence φ n ↔
      ∃ (a : Fin n → Fin m → M) (b : Fin n → Fin k → M),
        ∀ i j : Fin n, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j := by
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))
  let body : Language.ring.Formula (HGVar n m k) :=
    conjList (pairs.map (pairHalfGraphFormula φ n))
  let ev : HGVar n m k ≃ Fin (Fintype.card (HGVar n m k)) := Fintype.equivFin (HGVar n m k)
  let bodyFin : Language.ring.Formula (Fin (Fintype.card (HGVar n m k))) :=
    BoundedFormula.relabelEquiv ev body
  have hpairs : ∀ p : Fin n × Fin n, p ∈ pairs := by
    rintro ⟨i, j⟩
    simp [pairs]
  have hbody : ∀ v : HGVar n m k → M,
      body.Realize v ↔
        ∀ i j : Fin n,
          φ.Realize (Sum.elim (fun r => v (Sum.inl (i, r))) (fun s => v (Sum.inr (j, s)))) ↔
            i ≤ j := by
    intro v
    dsimp [body]
    rw [realize_conjList]
    constructor
    · intro h i j
      have hm : pairHalfGraphFormula φ n (i, j) ∈ pairs.map (pairHalfGraphFormula φ n) :=
        List.mem_map_of_mem (hpairs (i, j))
      exact (realize_pairHalfGraphFormula φ n (i, j) v).1 (h _ hm)
    · intro h ψ hψ
      rcases List.mem_map.1 hψ with ⟨⟨i, j⟩, _, rfl⟩
      exact (realize_pairHalfGraphFormula φ n (i, j) v).2 (h i j)
  change Formula.Realize
    (BoundedFormula.exs (BoundedFormula.relabel Sum.inr bodyFin))
    (default : Empty → M) ↔ _
  rw [BoundedFormula.realize_exs]
  have hex :
      (∃ xs : Fin (Fintype.card (HGVar n m k)) → M,
          BoundedFormula.Realize (BoundedFormula.relabel Sum.inr bodyFin)
            (default : Empty → M) xs) ↔
        ∃ v : HGVar n m k → M, body.Realize v := by
    constructor
    · rintro ⟨xs, hxs⟩
      rw [Formula.realize_relabel_sumInr bodyFin] at hxs
      change BoundedFormula.Realize (BoundedFormula.relabelEquiv ev body)
        xs (default : Fin 0 → M) at hxs
      rw [BoundedFormula.realize_relabelEquiv] at hxs
      exact ⟨xs ∘ ev, hxs⟩
    · rintro ⟨v, hv⟩
      refine ⟨v ∘ ev.symm, ?_⟩
      rw [Formula.realize_relabel_sumInr bodyFin]
      change BoundedFormula.Realize (BoundedFormula.relabelEquiv ev body)
        (v ∘ ev.symm) (default : Fin 0 → M)
      rw [BoundedFormula.realize_relabelEquiv]
      have hvev : (v ∘ ev.symm) ∘ ev = v := by
        ext x
        simp
      rwa [hvev]
  refine hex.trans ?_
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun i r => v (Sum.inl (i, r)), fun j s => v (Sum.inr (j, s)), (hbody v).1 hv⟩
  · rintro ⟨a, b, hab⟩
    let v : HGVar n m k → M := Sum.elim (fun p => a p.1 p.2) (fun q => b q.1 q.2)
    exact ⟨v, (hbody v).2 hab⟩

end SentenceTransfer

section AlgebraicHelpers

/-- Finite-support lemma for transcendence bases: any element algebraic over
`Algebra.adjoin R (Set.range v)` is already algebraic over `Algebra.adjoin R (v '' F)`
for some finite `F : Finset ι`. -/
private lemma mvPolynomial_aeval_mem_adjoin_of_support_subset
    {R L ι : Type*} [CommRing R] [CommRing L] [Algebra R L]
    (v : ι → L) (F : Finset ι) (q : MvPolynomial ι R)
    (hF : ∀ m ∈ q.support, ∀ i ∈ m.support, i ∈ F) :
    MvPolynomial.aeval v q ∈ Algebra.adjoin R (v '' (F : Set ι)) := by
  let AF := Algebra.adjoin R (v '' (F : Set ι))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Subalgebra.sum_mem AF (fun m hm => ?_)
  refine Subalgebra.mul_mem AF (Subalgebra.algebraMap_mem AF (q.coeff m)) ?_
  refine Subalgebra.prod_mem AF (fun i hi => ?_)
  refine Subalgebra.pow_mem AF ?_ (m i)
  exact Algebra.subset_adjoin ⟨i, hF m hm i hi, rfl⟩

private lemma finset_sum_coeff_apply {S ι : Type*} [Semiring S]
    (s : Finset ι) (f : ι → S[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

private lemma exists_finset_isAlgebraic_of_adjoin_range
    {R L ι : Type*} [CommRing R] [CommRing L] [Algebra R L]
    (v : ι → L) {x : L}
    (hx : IsAlgebraic (Algebra.adjoin R (Set.range v)) x) :
    ∃ F : Finset ι, IsAlgebraic (Algebra.adjoin R (v '' (F : Set ι))) x := by
  classical
  rcases hx with ⟨p, hp0, hpx⟩
  have hmem : ∀ d : ℕ, ∃ q : MvPolynomial ι R, MvPolynomial.aeval v q = (p.coeff d : L) := by
    intro d
    exact (SetLike.ext_iff.1 (Algebra.adjoin_range_eq_range_aeval R v) (p.coeff d : L)).1
      (p.coeff d).2
  choose q hq using hmem
  let F : Finset ι :=
    p.support.biUnion (fun d => (q d).support.biUnion (fun m => m.support))
  let AF := Algebra.adjoin R (v '' (F : Set ι))
  have hcoeff_mem : ∀ d : ℕ, (p.coeff d : L) ∈ AF := by
    intro d
    by_cases hd : d ∈ p.support
    · rw [← hq d]
      refine mvPolynomial_aeval_mem_adjoin_of_support_subset v F (q d) ?_
      intro m hm i hi
      exact Finset.mem_biUnion.2 ⟨d, hd, Finset.mem_biUnion.2 ⟨m, hm, hi⟩⟩
    · rw [Polynomial.notMem_support_iff.1 hd, ZeroMemClass.coe_zero]
      exact Subalgebra.zero_mem AF
  let pF : Polynomial AF :=
    ∑ d ∈ p.support, Polynomial.monomial d ⟨(p.coeff d : L), hcoeff_mem d⟩
  refine ⟨F, pF, ?_, ?_⟩
  · intro hpF0
    obtain ⟨d, hd⟩ : p.support.Nonempty := Polynomial.support_nonempty.2 hp0
    have hc : pF.coeff d = 0 := by simp [hpF0]
    have hc' : pF.coeff d = ⟨(p.coeff d : L), hcoeff_mem d⟩ := by
      change (∑ k ∈ p.support, Polynomial.monomial k (⟨(p.coeff k : L), hcoeff_mem k⟩ : AF)).coeff d = _
      rw [finset_sum_coeff_apply]
      simp [Polynomial.coeff_monomial, Finsupp.single_apply, hd]
    rw [hc'] at hc
    have hval0 : (p.coeff d : L) = 0 := congrArg Subtype.val hc
    have hpcd : p.coeff d = 0 := Subtype.ext hval0
    exact Polynomial.mem_support_iff.1 hd hpcd
  · have heval :
        Polynomial.aeval x pF =
          ∑ d ∈ p.support, (p.coeff d : L) * x ^ d := by
      simp only [pF, map_sum, Polynomial.aeval_monomial, Subalgebra.algebraMap_eq]
      rfl
    have heval_orig :
        Polynomial.aeval x p =
          ∑ d ∈ p.support, (p.coeff d : L) * x ^ d := by
      conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Subalgebra.algebraMap_eq]
      rfl
    rw [heval, ← heval_orig, hpx]

private lemma isAlgebraic_mono_subalgebra
    {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {A B : Subalgebra R L} (hAB : A ≤ B) {x : L} (hx : IsAlgebraic A x) :
    IsAlgebraic B x := by
  rcases hx with ⟨p, hp0, hpx⟩
  let incl : A →+* B := Subalgebra.inclusion hAB
  refine ⟨p.map incl, ?_, ?_⟩
  · intro h0
    apply hp0
    apply Polynomial.leadingCoeff_eq_zero.1
    rw [Polynomial.leadingCoeff]
    have hd : (p.map incl).coeff p.natDegree = 0 := by simp [h0]
    rw [Polynomial.coeff_map, ← map_zero incl] at hd
    exact Subalgebra.inclusion_injective hAB hd
  · have hcomp : (algebraMap B L).comp incl = algebraMap A L := rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hpx]

/-- Given `emb : ℕ ↪ ι` and any finite `F : Finset ι`, there exists a bijection `e : ι ≃ ι`
mapping every element of `F` into `Set.range emb`. -/
private lemma exists_equiv_image_subset_range
    {ι : Type*} (emb : ℕ ↪ ι) (F : Finset ι) :
    ∃ e : ι ≃ ι, ∀ t ∈ F, e t ∈ Set.range emb := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl ι, by simp⟩
  | @insert a F haF ih =>
    rcases ih with ⟨e, he⟩
    by_cases hmem : e a ∈ Set.range emb
    · refine ⟨e, ?_⟩
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | htF
      · exact hmem
      · exact he t htF
    · have hex : ∃ n : ℕ, emb n ∉ F.image e := by
        by_contra h_no
        have h_all : ∀ n : ℕ, emb n ∈ F.image e := fun n =>
          Classical.not_not.1 fun hn => h_no ⟨n, hn⟩
        let R := (Finset.range ((F.image e).card + 1)).image emb
        have hsub : R ⊆ F.image e := by
          intro y hy
          rcases Finset.mem_image.1 hy with ⟨n, _, rfl⟩
          exact h_all n
        have hcard : R.card ≤ (F.image e).card := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ emb.injective, Finset.card_range] at hcard
        omega
      rcases hex with ⟨n, hn⟩
      let τ : ι ≃ ι := Equiv.swap (e a) (emb n)
      refine ⟨e.trans τ, ?_⟩
      intro t ht
      simp only [Equiv.trans_apply]
      rcases Finset.mem_insert.1 ht with rfl | htF
      · simp [τ]
      · have hne1 : e t ≠ e a := fun h => haF (e.injective h ▸ htF)
        have hne2 : e t ≠ emb n := fun h => hn (h ▸ Finset.mem_image_of_mem e htF)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact he t htF

/-- Transporting `IsAlgebraic` along a ring automorphism `σ : L ≃+* L` that maps subalgebra `A`
into subalgebra `B`. -/
private lemma isAlgebraic_map_of_subalgebra_mapsTo
    {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    (σ : L ≃+* L) {A B : Subalgebra R L}
    (hAB : ∀ a : A, σ (a : L) ∈ B) {x : L} (hx : IsAlgebraic A x) :
    IsAlgebraic B (σ x) := by
  classical
  rcases hx with ⟨p, hp0, hpx⟩
  let fAB : A →+* B :=
    { toFun := fun a => ⟨σ (a : L), hAB a⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b => Subtype.ext (map_mul σ (a : L) (b : L))
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b => Subtype.ext (map_add σ (a : L) (b : L)) }
  have hfAB_inj : Function.Injective fAB := by
    intro a b hab
    exact Subtype.ext (σ.injective (congrArg Subtype.val hab))
  refine ⟨p.map fAB, ?_, ?_⟩
  · intro h0
    apply hp0
    apply Polynomial.leadingCoeff_eq_zero.1
    rw [Polynomial.leadingCoeff]
    have hd : (p.map fAB).coeff p.natDegree = 0 := by simp [h0]
    rw [Polynomial.coeff_map] at hd
    exact hfAB_inj (hd.trans (map_zero fAB).symm)
  · have hcomp : (algebraMap B L).comp fAB = σ.toRingHom.comp (algebraMap A L) := by
      ext a
      rfl
    change Polynomial.aeval (σ.toRingHom x) (p.map fAB) = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpx, map_zero]

/-- Over a countable integral domain `A ⊆ L` inside a field `L`, the subtype
`{ x : L // IsAlgebraic A x }` is countable. -/
private lemma countable_subtype_isAlgebraic
    (A : Type) [CommRing A] [IsDomain A] [Countable A]
    (L : Type) [Field L] [Algebra A L] [FaithfulSMul A L] :
    Countable { x : L // IsAlgebraic A x } := by
  have hA_card : #A ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hPoly_card : #(Polynomial A) ≤ ℵ₀ :=
    (Polynomial.cardinalMk_le_max (R := A)).trans (max_le hA_card le_rfl)
  have : Countable (Polynomial A) := Cardinal.mk_le_aleph0_iff.1 hPoly_card
  have : ∀ p : Polynomial A, Countable { x : L // x ∈ p.aroots L } := fun p => by
    have : Finite { x : L // x ∈ p.aroots L } :=
      Multiset.finite_toSet (p.aroots L)
    infer_instance
  let toRoot : { x : L // IsAlgebraic A x } → Σ p : Polynomial A, { x : L // x ∈ p.aroots L } :=
    fun x =>
      let p : Polynomial A := Classical.choose x.2
      have hp : p ≠ 0 ∧ Polynomial.aeval x.1 p = 0 := Classical.choose_spec x.2
      ⟨p, ⟨x.1, (Polynomial.mem_aroots (T := A) (S := L)).2 hp⟩⟩
  have hInj : Function.Injective toRoot := by
    intro u v huv
    exact Subtype.ext (congrArg (fun s => s.2.1) huv)
  exact hInj.countable

private lemma countable_adjoin_range
    {R L ι : Type} [CommRing R] [CommRing L] [Algebra R L]
    [Countable R] [Countable ι] (f : ι → L) :
    Countable (Algebra.adjoin R (Set.range f)) := by
  have hR : #R ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hι : #ι ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hMv : #(MvPolynomial ι R) ≤ ℵ₀ :=
    (MvPolynomial.cardinalMk_le_max (R := R) (σ := ι)).trans
      (max_le (max_le hR hι) le_rfl)
  have : Countable (MvPolynomial ι R) := Cardinal.mk_le_aleph0_iff.1 hMv
  let surj : MvPolynomial ι R → Algebra.adjoin R (Set.range f) := fun P =>
    ⟨MvPolynomial.aeval f P, by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩⟩
  have hSurj : Function.Surjective surj := by
    rintro ⟨y, hy⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    rcases hy with ⟨P, rfl⟩
    exact ⟨P, rfl⟩
  exact hSurj.countable

end AlgebraicHelpers

section Type0Stability

private abbrev ConstIdx (m k : ℕ) : Type :=
  (ℝ × Fin m) ⊕ (ℚ × Fin k)

private noncomputable def halfGraphPosSent {m k : ℕ}
    (φ : Language.ring.Formula (Fin m ⊕ Fin k)) (r : ℝ) (q : ℚ) :
    (Language.ring[[ConstIdx m k]]).Sentence :=
  Formula.equivSentence
    (φ.relabel (Sum.elim (fun i => Sum.inl (r, i)) (fun j => Sum.inr (q, j))))

private theorem isStableIn_type0
    (K₀ : Type) [Field K₀] [IsAlgClosed K₀] (p : ℕ) [CharP K₀ p]
    (m k : ℕ) (φ : Language.ring.Formula (Fin m ⊕ Fin k)) :
    let _ := FirstOrder.Ring.compatibleRingOfRing K₀
    φ.IsStableIn K₀ := by
  let _ : FirstOrder.Ring.CompatibleRing K₀ := FirstOrder.Ring.compatibleRingOfRing K₀
  by_contra hNotStable
  have hHG :
      ∀ n : ℕ, ∃ (a : Fin n → Fin m → K₀) (b : Fin n → Fin k → K₀),
        ∀ i j : Fin n, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j := by
    intro n
    by_contra hn
    exact hNotStable ⟨n, hn⟩
  let L_exp : Language.{0, 0} := Language.ring[[ConstIdx m k]]
  let lhom : Language.ring →ᴸ L_exp := Language.ring.lhomWithConstants (ConstIdx m k)
  let T_acf : L_exp.Theory := lhom.onTheory (Theory.ACF p)
  let T_hg : L_exp.Theory :=
    { s | ∃ (r : ℝ) (q : ℚ),
        (r ≤ (q : ℝ) ∧ s = halfGraphPosSent φ r q) ∨
        ((q : ℝ) < r ∧ s = (halfGraphPosSent φ r q).not) }
  let T_exp : L_exp.Theory := T_acf ∪ T_hg
  have hFinSat : T_exp.IsFinitelySatisfiable := by
    classical
    intro T₀ hT₀
    have hDecomp :
        ∀ s : T₀, s.1 ∈ T_acf ∨
          ∃ p : ℝ × ℚ,
            (p.1 ≤ (p.2 : ℝ) ∧ s.1 = halfGraphPosSent φ p.1 p.2) ∨
            ((p.2 : ℝ) < p.1 ∧ s.1 = (halfGraphPosSent φ p.1 p.2).not) := by
      intro s
      rcases hT₀ s.2 with hsA | ⟨r, q, hrq⟩
      · exact Or.inl hsA
      · exact Or.inr ⟨(r, q), hrq⟩
    let SubHG := { s : T₀ // s.1 ∉ T_acf }
    have hSub : ∀ u : SubHG,
        ∃ p : ℝ × ℚ,
          (p.1 ≤ (p.2 : ℝ) ∧ u.1.1 = halfGraphPosSent φ p.1 p.2) ∨
          ((p.2 : ℝ) < p.1 ∧ u.1.1 = (halfGraphPosSent φ p.1 p.2).not) := by
      intro u
      rcases hDecomp u.1 with hA | hEx
      · exact False.elim (u.2 hA)
      · exact hEx
    choose rq hrq using hSub
    let S : Finset ℝ :=
      (Finset.univ : Finset SubHG).biUnion (fun u => {(rq u).1, ((rq u).2 : ℝ)})
    let n : ℕ := S.card
    let eS : Fin n ≃o S := S.orderIsoOfFin rfl
    rcases hHG n with ⟨a, b, hab⟩
    let val : ConstIdx m k → K₀ := fun
      | Sum.inl (r, i) =>
          if hr : r ∈ S then a (eS.symm ⟨r, hr⟩) i else 0
      | Sum.inr (q, j) =>
          if hq : (q : ℝ) ∈ S then b (eS.symm ⟨(q : ℝ), hq⟩) j else 0
    let _ : (constantsOn (ConstIdx m k)).Structure K₀ := constantsOn.structure val
    have hModel_acf : K₀ ⊨ T_acf := (LHom.onTheory_model lhom (Theory.ACF p)).2 inferInstance
    have hRealizePos :
        ∀ (r : ℝ) (hr : r ∈ S) (q : ℚ) (hq : (q : ℝ) ∈ S),
          K₀ ⊨ halfGraphPosSent φ r q ↔ r ≤ (q : ℝ) := by
      intro r hr q hq
      dsimp [halfGraphPosSent]
      rw [Formula.realize_equivSentence, Formula.realize_relabel]
      have hcon :
          (fun x : ConstIdx m k => (Language.ring.con x : K₀)) ∘
              Sum.elim (fun i => Sum.inl (r, i)) (fun j => Sum.inr (q, j)) =
            Sum.elim (a (eS.symm ⟨r, hr⟩)) (b (eS.symm ⟨(q : ℝ), hq⟩)) := by
        ext x
        cases x with
        | inl i =>
          change val (Sum.inl (r, i)) = _
          simp [val, hr]
        | inr j =>
          change val (Sum.inr (q, j)) = _
          simp [val, hq]
      rw [hcon, hab]
      exact (OrderIso.le_iff_le eS.symm).trans Subtype.mk_le_mk
    have hModelT₀ : K₀ ⊨ (T₀ : L_exp.Theory) := by
      refine ⟨fun s hs => ?_⟩
      by_cases hsA : s ∈ T_acf
      · exact Theory.realize_sentence_of_mem T_acf hsA
      · let u : SubHG := ⟨⟨s, hs⟩, hsA⟩
        have hrS : (rq u).1 ∈ S := by
          refine Finset.mem_biUnion.2 ⟨u, Finset.mem_univ u, ?_⟩
          simp
        have hqS : ((rq u).2 : ℝ) ∈ S := by
          refine Finset.mem_biUnion.2 ⟨u, Finset.mem_univ u, ?_⟩
          simp
        rcases hrq u with ⟨hle, heq⟩ | ⟨hgt, heq⟩
        · change s = _ at heq
          rw [heq]
          exact (hRealizePos (rq u).1 hrS (rq u).2 hqS).2 hle
        · change s = _ at heq
          rw [heq, Sentence.realize_not, hRealizePos (rq u).1 hrS (rq u).2 hqS]
          exact not_le_of_gt hgt
    exact Theory.Model.isSatisfiable K₀
  have hSat : T_exp.IsSatisfiable :=
    Theory.isSatisfiable_iff_isFinitelySatisfiable.2 hFinSat
  rcases hSat with ⟨M⟩
  let _ : Language.ring.Structure M := lhom.reduct M
  have hM_acf_exp : (M : Type) ⊨ T_acf := Theory.Model.mono M.is_model Set.subset_union_left
  have hM_acf : (Theory.ACF p).Model M := (LHom.onTheory_model lhom (Theory.ACF p)).1 hM_acf_exp
  let _ : Field M := @FirstOrder.Field.fieldOfModelACF p M _ hM_acf
  have : Theory.field.Model M := @FirstOrder.Field.modelField_of_modelACF p M _ hM_acf
  let _ : FirstOrder.Ring.CompatibleRing M := FirstOrder.Field.compatibleRingOfModelField M
  have : IsAlgClosed M := @FirstOrder.Field.isAlgClosed_of_model_ACF p M _ _ hM_acf
  let c : ℝ → Fin m → M :=
    fun r i => (Language.ring.con (Sum.inl (r, i) : ConstIdx m k) : M)
  let d : ℚ → Fin k → M :=
    fun q j => (Language.ring.con (Sum.inr (q, j) : ConstIdx m k) : M)
  have hM_hg : (M : Type) ⊨ T_hg := Theory.Model.mono M.is_model Set.subset_union_right
  have hPosIff :
      ∀ (r : ℝ) (q : ℚ),
        (M : Type) ⊨ halfGraphPosSent φ r q ↔ φ.Realize (Sum.elim (c r) (d q)) := by
    intro r q
    dsimp [halfGraphPosSent]
    rw [Formula.realize_equivSentence, Formula.realize_relabel]
    have hcomp :
        (fun a : ConstIdx m k => (Language.ring.con a : M)) ∘
            Sum.elim (fun i => Sum.inl (r, i)) (fun j => Sum.inr (q, j)) =
          Sum.elim (c r) (d q) := by
      ext x
      cases x <;> rfl
    rw [hcomp]
  have hHalfGraph :
      ∀ (r : ℝ) (q : ℚ), φ.Realize (Sum.elim (c r) (d q)) ↔ r ≤ (q : ℝ) := by
    intro r q
    by_cases hrq : r ≤ (q : ℝ)
    · have hmem : halfGraphPosSent φ r q ∈ T_hg := ⟨r, q, Or.inl ⟨hrq, rfl⟩⟩
      have hsat : (M : Type) ⊨ halfGraphPosSent φ r q :=
        Theory.realize_sentence_of_mem T_hg hmem
      exact iff_of_true ((hPosIff r q).1 hsat) hrq
    · have hgt : (q : ℝ) < r := lt_of_not_ge hrq
      have hmem : (halfGraphPosSent φ r q).not ∈ T_hg := ⟨r, q, Or.inr ⟨hgt, rfl⟩⟩
      have hsat : (M : Type) ⊨ (halfGraphPosSent φ r q).not :=
        Theory.realize_sentence_of_mem T_hg hmem
      rw [Sentence.realize_not, hPosIff r q] at hsat
      exact iff_of_false hsat hrq
  have hc_inj : Function.Injective c := by
    intro r₁ r₂ hcEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      have h₁ : φ.Realize (Sum.elim (c r₁) (d q)) := (hHalfGraph r₁ q).2 (le_of_lt hq₁)
      have h₂ : ¬ φ.Realize (Sum.elim (c r₂) (d q)) :=
        fun h => not_le_of_gt hq₂ ((hHalfGraph r₂ q).1 h)
      rw [hcEq] at h₁
      exact h₂ h₁
    · obtain ⟨q, hq₂, hq₁⟩ := exists_rat_btwn hgt
      have h₂ : φ.Realize (Sum.elim (c r₂) (d q)) := (hHalfGraph r₂ q).2 (le_of_lt hq₂)
      have h₁ : ¬ φ.Realize (Sum.elim (c r₁) (d q)) :=
        fun h => not_le_of_gt hq₁ ((hHalfGraph r₁ q).1 h)
      rw [← hcEq] at h₂
      exact h₁ h₂
  have hM_uncount : ℵ₀ < #(M : Type) := by
    by_contra hM_not_lt
    have hM_le : #(M : Type) ≤ ℵ₀ := le_of_not_gt hM_not_lt
    have : Countable M := Cardinal.mk_le_aleph0_iff.1 hM_le
    have hCountR : Countable ℝ := hc_inj.countable
    exact not_countable hCountR
  let dFlat : ℚ × Fin k → M := fun p => d p.1 p.2
  let R₀ : Subalgebra ℤ M := Algebra.adjoin ℤ (Set.range dFlat)
  have : Countable R₀ := countable_adjoin_range dFlat
  have hR₀_card : #R₀ ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have : FaithfulSMul R₀ M :=
    ⟨fun {r₁ r₂} h => Subtype.ext (by simpa [Algebra.smul_def] using h (1 : M))⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R₀ M
  let ι : Type := s
  let v : ι → M := Subtype.val
  have hv : IsTranscendenceBasis R₀ v := hs
  have hCardEq : #(M : Type) = #ι :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' v hv hR₀_card hM_uncount
  have hι_uncount : ℵ₀ < #ι := hCardEq ▸ hM_uncount
  have : Infinite ι := Cardinal.infinite_iff.2 (le_of_lt hι_uncount)
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let A₀ : Subalgebra R₀ M := Algebra.adjoin R₀ (Set.range (v ∘ emb))
  have hA₀_eq : A₀ = Algebra.adjoin R₀ (v '' Set.range emb) := by
    dsimp [A₀]
    rw [Set.range_comp]
  have : Countable A₀ := countable_adjoin_range (v ∘ emb)
  have : FaithfulSMul A₀ M :=
    ⟨fun {a₁ a₂} h => Subtype.ext (by simpa [Algebra.smul_def] using h (1 : M))⟩
  have : Countable { x : M // IsAlgebraic A₀ x } := countable_subtype_isAlgebraic A₀ M
  let _ : IsAlgClosure (Algebra.adjoin R₀ (Set.range v)) M :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  have hOrbit :
      ∀ r : ℝ, ∃ y : Fin m → { x : M // IsAlgebraic A₀ x },
        ∀ q : ℚ, φ.Realize (Sum.elim (fun i => (y i).1) (d q)) ↔ r ≤ (q : ℝ) := by
    classical
    intro r
    have hFinSup :
        ∀ i : Fin m, ∃ F : Finset ι,
          IsAlgebraic (Algebra.adjoin R₀ (v '' (F : Set ι))) (c r i) := by
      intro i
      exact exists_finset_isAlgebraic_of_adjoin_range v (hv.isAlgebraic.1 (c r i))
    choose Fi hFi using hFinSup
    let Fr : Finset ι := Finset.univ.biUnion Fi
    have hFr_alg :
        ∀ i : Fin m, IsAlgebraic (Algebra.adjoin R₀ (v '' (Fr : Set ι))) (c r i) := by
      intro i
      refine isAlgebraic_mono_subalgebra ?_ (hFi i)
      refine Algebra.adjoin_mono (Set.image_mono ?_)
      intro t ht
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ht⟩
    obtain ⟨er, her⟩ := exists_equiv_image_subset_range emb Fr
    let S_full : Subalgebra R₀ M := Algebra.adjoin R₀ (Set.range v)
    let eBase : S_full ≃ₐ[R₀] S_full :=
      hv.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R₀ er).trans hv.1.aevalEquiv)
    let σ : M ≃+* M := IsAlgClosure.equivOfEquiv M M eBase.toRingEquiv
    have hσ_Sfull : ∀ u : S_full, σ (u : M) = (eBase u : M) := by
      intro u
      exact IsAlgClosure.equivOfEquiv_algebraMap M M eBase.toRingEquiv u
    have hσ_R₀ : ∀ z : R₀, σ (z : M) = (z : M) := by
      intro z
      have hz : (z : M) = ((algebraMap R₀ S_full z : S_full) : M) := rfl
      rw [hz, hσ_Sfull, AlgEquiv.commutes]
    have hσ_v : ∀ t : ι, σ (v t) = v (er t) := by
      intro t
      let vt : S_full := ⟨v t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
      let vert : S_full := ⟨v (er t), Algebra.subset_adjoin ⟨er t, rfl⟩⟩
      have hvt_aeval : hv.1.aevalEquiv (MvPolynomial.X t) = vt := by
        ext
        simp [vt]
      have hvert_aeval : hv.1.aevalEquiv (MvPolynomial.X (er t)) = vert := by
        ext
        simp [vert]
      have hvt_symm : hv.1.aevalEquiv.symm vt = MvPolynomial.X t :=
        (AlgEquiv.symm_apply_eq hv.1.aevalEquiv).2 hvt_aeval.symm
      have heBase_vt : eBase vt = vert := by
        change hv.1.aevalEquiv ((MvPolynomial.renameEquiv R₀ er) (hv.1.aevalEquiv.symm vt)) = vert
        rw [hvt_symm, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hvert_aeval]
      change σ (vt : M) = (vert : M)
      rw [hσ_Sfull, heBase_vt]
    have hMapsTo :
        ∀ a : Algebra.adjoin R₀ (v '' (Fr : Set ι)), σ (a : M) ∈ A₀ := by
      intro a
      rw [hA₀_eq]
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ a.2
      · rintro _ ⟨t, htFr, rfl⟩
        rw [hσ_v t]
        exact Algebra.subset_adjoin ⟨er t, her t htFr, rfl⟩
      · intro z
        change σ (z : M) ∈ _
        rw [hσ_R₀ z]
        exact Subalgebra.algebraMap_mem _ z
      · intro x y _ _ hx hy
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    refine ⟨fun i => ⟨σ (c r i), isAlgebraic_map_of_subalgebra_mapsTo σ hMapsTo (hFr_alg i)⟩, ?_⟩
    intro q
    let σL : Language.ring.Equiv M M := (FirstOrder.Ring.languageEquivEquivRingEquiv).symm σ
    have hσ_d : ∀ j : Fin k, σ (d q j) = d q j := by
      intro j
      exact hσ_R₀ ⟨d q j, Algebra.subset_adjoin ⟨(q, j), rfl⟩⟩
    have hcomp :
        Sum.elim (fun i => σ (c r i)) (d q) =
          (σL : M → M) ∘ Sum.elim (c r) (d q) := by
      ext x
      cases x with
      | inl i => rfl
      | inr j =>
        change d q j = σ (d q j)
        exact (hσ_d j).symm
    rw [hcomp, StrongHomClass.realize_formula σL φ]
    exact hHalfGraph r q
  choose Φ hΦ using hOrbit
  have hΦ_inj : Function.Injective Φ := by
    intro r₁ r₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      have h₁ : φ.Realize (Sum.elim (fun i => (Φ r₁ i).1) (d q)) :=
        (hΦ r₁ q).2 (le_of_lt hq₁)
      have h₂ : ¬ φ.Realize (Sum.elim (fun i => (Φ r₂ i).1) (d q)) :=
        fun h => not_le_of_gt hq₂ ((hΦ r₂ q).1 h)
      rw [hEq] at h₁
      exact h₂ h₁
    · obtain ⟨q, hq₂, hq₁⟩ := exists_rat_btwn hgt
      have h₂ : φ.Realize (Sum.elim (fun i => (Φ r₂ i).1) (d q)) :=
        (hΦ r₂ q).2 (le_of_lt hq₂)
      have h₁ : ¬ φ.Realize (Sum.elim (fun i => (Φ r₁ i).1) (d q)) :=
        fun h => not_le_of_gt hq₁ ((hΦ r₁ q).1 h)
      rw [← hEq] at h₂
      exact h₁ h₂
  have hCountR : Countable ℝ := hΦ_inj.countable
  exact not_countable hCountR

end Type0Stability

/-- Every algebraically closed field `K` is model-theoretically stable as a ring. -/
theorem isStableRing_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    FirstOrder.Ring.IsStableRing K := by
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  intro m k φ
  have hp : (ringChar K).Prime ∨ ringChar K = 0 := CharP.char_is_prime_or_zero K (ringChar K)
  rcases hp with hpPrime | hpZero
  · have hComplete : (Theory.ACF (ringChar K)).IsComplete :=
      FirstOrder.Field.ACF_isComplete (Or.inl hpPrime)
    have : Fact (ringChar K).Prime := ⟨hpPrime⟩
    let K₀ : Type := AlgebraicClosure (ZMod (ringChar K))
    let _ : FirstOrder.Ring.CompatibleRing K₀ := FirstOrder.Ring.compatibleRingOfRing K₀
    have : CharP K₀ (ringChar K) :=
      (RingHom.charP_iff_charP (algebraMap (ZMod (ringChar K)) K₀) (ringChar K)).1 inferInstance
    obtain ⟨n, hn⟩ := isStableIn_type0 K₀ (ringChar K) m k φ
    refine ⟨n, ?_⟩
    rw [← realize_halfGraphSentence (M := K) φ n]
    rw [← realize_halfGraphSentence (M := K₀) φ n] at hn
    rw [hComplete.realize_sentence_iff (halfGraphSentence φ n) K,
      ← hComplete.realize_sentence_iff (halfGraphSentence φ n) K₀]
    exact hn
  · have hComplete : (Theory.ACF 0).IsComplete :=
      FirstOrder.Field.ACF_isComplete (Or.inr rfl)
    have : CharP K 0 := hpZero ▸ (inferInstance : CharP K (ringChar K))
    let K₀ : Type := AlgebraicClosure ℚ
    let _ : FirstOrder.Ring.CompatibleRing K₀ := FirstOrder.Ring.compatibleRingOfRing K₀
    have : CharP K₀ 0 :=
      (RingHom.charP_iff_charP (algebraMap ℚ K₀) 0).1 inferInstance
    obtain ⟨n, hn⟩ := isStableIn_type0 K₀ 0 m k φ
    refine ⟨n, ?_⟩
    rw [← realize_halfGraphSentence (M := K) φ n]
    rw [← realize_halfGraphSentence (M := K₀) φ n] at hn
    rw [hComplete.realize_sentence_iff (halfGraphSentence φ n) K,
      ← hComplete.realize_sentence_iff (halfGraphSentence φ n) K₀]
    exact hn

end StableFieldConjecture
