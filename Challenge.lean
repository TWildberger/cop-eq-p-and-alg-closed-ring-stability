/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.

Verbatim upstream challenge theorem statements from `google-deepmind/formal-conjectures`
(pinned commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`):
  1. `FormalConjectures/Wikipedia/ComplexityClasses.lean`:
     `ComplexityTheory.coP_eq_P`
  2. `FormalConjectures/Wikipedia/StableFieldConjecture.lean`:
     `StableFieldConjecture.isStableRing_of_isAlgClosed`
-/
module


public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Sym.Sym2
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.Order.BooleanAlgebra.Basic

@[expose] public section

section UpstreamDefsInlined

/-!
# Shared Upstream Definitions (`FormalConjectures`)

Character-for-character upstream declarations extracted from `google-deepmind/formal-conjectures`
at commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`:
* `FormalConjecturesForMathlib/Computability/BitstringEncoding.lean`: `BitstringEncoding`,
  `BitstringEncoding.bitEncode`, `BitstringEncoding.bitDecode`, `delimit`, `undelimit`,
  `undelimitBlocksAux`, `undelimitBlocks`, and canonical `Bool` / `List` instances
* `FormalConjecturesForMathlib/Computability/Complexity.lean`: `ComplexityTheory.DecisionProblem`,
  `ComplexityTheory.DecisionComplexityClass`, `ComplexityTheory.IsPolyTimeWithEncoding`,
  `ComplexityTheory.IsPolyTime`, `ComplexityTheory.P`, `ComplexityTheory.NP`,
  `ComplexityTheory.coNP`
* `FormalConjecturesForMathlib/ModelTheory/Stability.lean`:
  `FirstOrder.Language.Formula.IsStableIn`, `FirstOrder.Language.IsStableStructure`,
  `FirstOrder.Ring.IsStableRing`
-/

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding (α : Type*) extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (delimit l).length + 2 = 2 * (l.length + 1) + 1
    rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_right_comm]

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b t ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, length_delimit]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (Nat.lt_add_of_pos_left (Nat.succ_pos _)))

theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ f => rfl
  | cons b t ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hfuel)
    | succ f =>
      have hf : t.length ≤ f := Nat.le_of_succ_le_succ hfuel
      cases b with
      | nil =>
        show (some ([], (t.map delimit).flatten)).bind
          (fun p => (undelimitBlocksAux f p.2).map (p.1 :: ·)) = some ([] :: t)
        change (undelimitBlocksAux f ((t.map delimit).flatten)).map ([] :: ·) = some ([] :: t)
        rw [ih f hf]
        rfl
      | cons hd tl =>
        have hund : undelimit (delimit (hd :: tl) ++ (t.map delimit).flatten) =
            some (hd :: tl, (t.map delimit).flatten) :=
          undelimit_delimit (hd :: tl) ((t.map delimit).flatten)
        show (undelimit ((List.map delimit ((hd :: tl) :: t)).flatten)).bind
          (fun p => (undelimitBlocksAux f p.2).map (p.1 :: ·)) = some ((hd :: tl) :: t)
        rw [List.map_cons, List.flatten_cons, hund]
        change (undelimitBlocksAux f ((t.map delimit).flatten)).map ((hd :: tl) :: ·) =
          some ((hd :: tl) :: t)
        rw [ih f hf]
        rfl

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

end BitstringEncodings

namespace ComplexityTheory

open Computability Turing

/-- The type of decision problems. -/
abbrev DecisionProblem := List Bool → Bool

/-- The type of complexity classes. We define these as sets of decision problems. -/
abbrev DecisionComplexityClass := Set DecisionProblem

/-- `IsPolyTimeWithEncoding ea eb f` asserts that `f` is computable in polynomial time
when its input and output are encoded via the given `Encoding`s `ea` and `eb`. -/
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/-- A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass. -/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩

/-- The class P is the set of decision problems decidable in polynomial time by a deterministic
Turing machine. -/
def P : DecisionComplexityClass :=
  { L | IsPolyTime L }

/-- The class NP is the set of decision problems `L` admitting a poly-time verifier. -/
def NP : DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTime R ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) }

/-- The class coNP is the set of decision problems whose complements are in NP. -/
def coNP : DecisionComplexityClass :=
  { L | Lᶜ ∈ NP }

end ComplexityTheory

namespace FirstOrder

namespace Language

/-- A partitioned formula `φ : L.Formula (α ⊕ β)` is *stable* in an `L`-structure `M` if there is
a finite bound `n` such that `M` contains no `n`-element half-graph defined by `φ`. -/
def Formula.IsStableIn {L : Language} {α β : Type*} (φ : L.Formula (α ⊕ β))
    (M : Type*) [L.Structure M] : Prop :=
  ∃ n : ℕ, ¬ ∃ (a : Fin n → α → M) (b : Fin n → β → M),
    ∀ i j : Fin n, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j

/-- An `L`-structure `M` is *model-theoretically stable* if every finitely partitioned formula
`φ : L.Formula (Fin m ⊕ Fin k)` is stable in `M`. -/
def IsStableStructure (L : Language) (M : Type*) [L.Structure M] : Prop :=
  ∀ (m k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)), φ.IsStableIn M

end Language

namespace Ring

/-- A ring `R` is *model-theoretically stable* if its structure in `Language.ring` (via
`compatibleRingOfRing R`) is stable. -/
def IsStableRing (R : Type*) [Ring R] : Prop :=
  let _ := compatibleRingOfRing R
  Language.ring.IsStableStructure R

end Ring

end FirstOrder

end UpstreamDefsInlined

namespace ComplexityTheory

theorem coP_eq_P :
    { L | Lᶜ ∈ P } = P := by
  sorry

end ComplexityTheory

namespace StableFieldConjecture

open FirstOrder FirstOrder.Language

theorem isStableRing_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    FirstOrder.Ring.IsStableRing K := by
  sorry

end StableFieldConjecture
