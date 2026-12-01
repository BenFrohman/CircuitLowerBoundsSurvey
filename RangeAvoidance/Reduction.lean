/-
Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
Author: Benjamin Stanley Frohman
-/
import Mathlib

/-!
# RangeAvoidance.Reduction

A finite combinatorial model of the diagonalization in Section 1 of
"Range Avoidance and Frontier Circuit Lower Bounds" (B. S. Frohman, 2026).

* Strings in `{0,1}^m` are `Str m := Fin m → Bool`.
* `Circuit n s` is a fan-in-two circuit on `n` inputs with `s` gates, each gate carrying one of the
  16 binary Boolean operations. Wire `0` is the constant `false`, wires `1, …, n` are the inputs,
  wire `n + 1 + j` is gate `j`, and gate `j` reads wires `< n + 1 + j` (indices taken modulo
  `n + 1 + j`). The output is wire `n + s`.
* `AvoidSolver` is any total function that, given `f : {0,1}^m → {0,1}^N` with `m < N`, returns a
  string outside the range of `f`. Such solvers exist (`AvoidSolver.nonempty`).

This is not a formalization of complexity classes, of `FS₂P`, or of `S₂E`: uniformity and running
time are not modelled. What is proved is the combinatorial core of the reduction:

* `card_circuit`, `card_circuit_le`: `#Circuit n s = 16^s (n+s)^(2s) ≤ 2^(2ts)` when `4(n+s) ≤ 2^t`;
* `paper_encoding`: for `n ≥ 16` and the paper's size `s = ⌊2^n/(2n)⌋`, circuits of size `s` have an
  injective encoding into `m < 2^n` bits;
* `S2E_circuit_lower_bound`: for `n ≥ 16`, the truth table returned by any Avoid solver on the
  truth-table generator `G_n` is not the truth table of any circuit of size `⌊2^n/(2n)⌋`;
* `poly_encoding_exists` and `NP_circuit_lower_bound_from_succinct_avoid`: the succinct analogue
  for size `n^k`.
-/

namespace RangeAvoidanceReduction

/-- Bit strings of length `m`, i.e. `{0,1}^m`. -/
abbrev Str (m : ℕ) := Fin m → Bool

/-- A fan-in-two Boolean circuit with `n` inputs and `s` gates. -/
structure Circuit (n s : ℕ) where
  gateType : Fin s → Fin 16
  left : Fin s → Fin (n + s)
  right : Fin s → Fin (n + s)

/-- A circuit is the same data as a triple of functions. -/
def Circuit.equivTriple (n s : ℕ) :
    Circuit n s ≃ (Fin s → Fin 16) × (Fin s → Fin (n + s)) × (Fin s → Fin (n + s)) where
  toFun c := (c.gateType, c.left, c.right)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n s : ℕ) : Fintype (Circuit n s) :=
  Fintype.ofEquiv _ (Circuit.equivTriple n s).symm

instance (n s : ℕ) : Nonempty (Circuit n s) :=
  ⟨⟨fun _ => 0, fun j => ⟨0, by have := j.isLt; omega⟩, fun j => ⟨0, by have := j.isLt; omega⟩⟩⟩

/-- The binary Boolean operation number `op` (its truth table is the 4-bit binary expansion). -/
def evalGateOp (op : Fin 16) (b1 b2 : Bool) : Bool :=
  op.val.testBit ((if b1 then 2 else 0) + (if b2 then 1 else 0))

/-- Value of wire `k`, given the values `f` of all earlier wires. -/
def wireStep {n s : ℕ} (C : Circuit n s) (x : Str n) (k : ℕ) (f : ℕ → Bool) : Bool :=
  if k = 0 then false
  else if h : k - 1 < n then x ⟨k - 1, h⟩
  else if h2 : k - 1 - n < s then
    evalGateOp (C.gateType ⟨k - 1 - n, h2⟩) (f ((C.left ⟨k - 1 - n, h2⟩).val % k))
      (f ((C.right ⟨k - 1 - n, h2⟩).val % k))
  else false

/-- `wires C x k i` is the value of wire `i` for `i < k`. -/
def wires {n s : ℕ} (C : Circuit n s) (x : Str n) : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | k + 1 => fun i => if i < k then wires C x k i else wireStep C x k (wires C x k)

/-- The output of the circuit: wire `n + s`. -/
def eval {n s : ℕ} (C : Circuit n s) (x : Str n) : Bool :=
  wires C x (n + s + 1) (n + s)

/-- Indexing of truth tables: position `i < 2^n` of a truth table is the input `inputEquiv n i`. -/
def inputEquiv (n : ℕ) : Fin (2 ^ n) ≃ Str n :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv)

/-- The truth table of a circuit, a string of length `N = 2^n`. -/
def truthTable {n s : ℕ} (C : Circuit n s) : Str (2 ^ n) :=
  fun i => eval C (inputEquiv n i)

/-- The truth-table generator `G_n : {0,1}^m → {0,1}^N` attached to a decoding of `m`-bit strings
into circuits of size `s`. -/
def TTGen {s : ℕ} (n m : ℕ) (decode : Str m → Circuit n s) : Str m → Str (2 ^ n) :=
  fun enc => truthTable (decode enc)

/-- A (total) Range Avoidance solver: on `f : {0,1}^m → {0,1}^N` with `m < N` it returns a string
outside the range of `f`. -/
structure AvoidSolver where
  A : {m N : ℕ} → (Str m → Str N) → Str N
  correct : ∀ {m N : ℕ} (f : Str m → Str N), m < N → A f ∉ Set.range f

/-! ### Counting -/

theorem card_str (m : ℕ) : Fintype.card (Str m) = 2 ^ m := by
  simp [Str, Fintype.card_fun]

/-- A map `{0,1}^m → {0,1}^N` with `m < N` is not surjective. -/
theorem exists_not_mem_range {m N : ℕ} (f : Str m → Str N) (h : m < N) :
    ∃ y, y ∉ Set.range f := by
  by_contra hcon
  push_neg at hcon
  have hsurj : Function.Surjective f := fun y => hcon y
  have hle := Fintype.card_le_of_surjective f hsurj
  rw [card_str, card_str] at hle
  have hlt : 2 ^ m < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) h
  omega

/-- Avoid solvers exist, so the hypothesis `AvoidSolver` is not vacuous. -/
noncomputable def classicalSolver : AvoidSolver where
  A := fun {m N} f => if h : m < N then (exists_not_mem_range f h).choose else fun _ => false
  correct := by
    intro m N f h
    simp only [dif_pos h]
    exact (exists_not_mem_range f h).choose_spec

theorem AvoidSolver.nonempty : Nonempty AvoidSolver := ⟨classicalSolver⟩

theorem card_circuit (n s : ℕ) :
    Fintype.card (Circuit n s) = 16 ^ s * (n + s) ^ s * (n + s) ^ s := by
  rw [Fintype.card_congr (Circuit.equivTriple n s)]
  simp [Fintype.card_prod, Fintype.card_fun, mul_assoc]

theorem card_circuit_le {n s t : ℕ} (h : 4 * (n + s) ≤ 2 ^ t) :
    Fintype.card (Circuit n s) ≤ 2 ^ (2 * t * s) := by
  rw [card_circuit, ← mul_pow, ← mul_pow]
  have h1 : 16 * (n + s) * (n + s) ≤ 2 ^ t * 2 ^ t := by
    have := Nat.mul_le_mul h h
    calc 16 * (n + s) * (n + s) = 4 * (n + s) * (4 * (n + s)) := by ring
      _ ≤ 2 ^ t * 2 ^ t := this
  calc (16 * (n + s) * (n + s)) ^ s ≤ (2 ^ t * 2 ^ t) ^ s := Nat.pow_le_pow_left h1 s
    _ = 2 ^ (2 * t * s) := by rw [← pow_add, ← pow_mul]; congr 1; ring

/-- An injective encoding of circuits into `m`-bit strings exists as soon as there are at most `2^m`
circuits. -/
theorem exists_injective_encoding {n s m : ℕ} (h : Fintype.card (Circuit n s) ≤ 2 ^ m) :
    ∃ encode : Circuit n s → Str m, Function.Injective encode := by
  have h' : Fintype.card (Circuit n s) ≤ Fintype.card (Str m) := by rw [card_str]; exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h'
  exact ⟨e, e.injective⟩

/-- `c * n ≤ 2^n` propagates upward from `n₀`. -/
theorem mul_le_two_pow {c n₀ : ℕ} (h1 : c * n₀ ≤ 2 ^ n₀) (h2 : c ≤ 2 ^ n₀) :
    ∀ n, n₀ ≤ n → c * n ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h1
  | succ k hk ih =>
    have h3 : 2 ^ n₀ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [mul_add, mul_one, pow_succ]
    linarith

/-! ### The non-succinct reduction (Section 1 of the paper) -/

/-- The paper's circuit size `s = ⌊2^n/(2n)⌋`. -/
def paperSize (n : ℕ) : ℕ := 2 ^ n / (2 * n)

/-- For `n ≥ 16`, circuits of size `⌊2^n/(2n)⌋` have an injective encoding into fewer than
`N = 2^n` bits (step 1 of the paper: `m < N`). -/
theorem paper_encoding (n : ℕ) (hn : 16 ≤ n) :
    ∃ m : ℕ, m < 2 ^ n ∧
      ∃ encode : Circuit n (paperSize n) → Str m, Function.Injective encode := by
  set s := paperSize n with hs
  have hdiv : s * (2 * n) ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) (2 * n)
  have h32 : 32 * n ≤ 2 ^ n := mul_le_two_pow (n₀ := 16) (by norm_num) (by norm_num) n hn
  have h2n : 2 * n ≤ 2 ^ n := by omega
  have hspos : 0 < s := Nat.div_pos h2n (by omega)
  -- `16 (n + s) ≤ 2^n`
  have h32s : 32 * s ≤ 2 ^ n := by nlinarith
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc 2 ^ n = 2 ^ ((n - 2) + 2) := by congr 1; omega
      _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; ring
  have h4 : 4 * (n + s) ≤ 2 ^ (n - 2) := by omega
  refine ⟨2 * (n - 2) * s, ?_, exists_injective_encoding (card_circuit_le h4)⟩
  calc 2 * (n - 2) * s < 2 * n * s := by
        apply Nat.mul_lt_mul_of_pos_right _ hspos; omega
    _ = s * (2 * n) := by ring
    _ ≤ 2 ^ n := hdiv

/-- Core diagonalization: if `decode : {0,1}^m → Circuit n s` is onto and `m < 2^n`, the string
`y = A(G_n)` is not the truth table of any circuit of size `s`. -/
theorem no_circuit_computes_avoid_output (solver : AvoidSolver) {n s m : ℕ} (hm : m < 2 ^ n)
    (decode : Str m → Circuit n s) (hdec : Function.Surjective decode) :
    ∀ C : Circuit n s, truthTable C ≠ solver.A (TTGen n m decode) := by
  intro C hC
  obtain ⟨enc, henc⟩ := hdec C
  apply solver.correct (TTGen n m decode) hm
  refine ⟨enc, ?_⟩
  show truthTable (decode enc) = solver.A (TTGen n m decode)
  rw [henc]
  exact hC

/-- The same statement, phrased with the hard language `L(x) = y_x`. -/
theorem no_circuit_for_language (solver : AvoidSolver) {n s m : ℕ} (hm : m < 2 ^ n)
    (decode : Str m → Circuit n s) (hdec : Function.Surjective decode) :
    ¬ ∃ C : Circuit n s, ∀ x : Str n,
        eval C x = solver.A (TTGen n m decode) ((inputEquiv n).symm x) := by
  rintro ⟨C, hC⟩
  apply no_circuit_computes_avoid_output solver hm decode hdec C
  funext i
  simp only [truthTable]
  rw [hC, Equiv.symm_apply_apply]

/-- Section 1, steps 1–2, at the paper's parameters: for every `n ≥ 16` there is a generator
`G_n : {0,1}^m → {0,1}^(2^n)` with `m < 2^n` whose range is exactly the set of truth tables of
circuits of size `⌊2^n/(2n)⌋`, and the solver's output `A(G_n)` is the truth table of no such
circuit. -/
theorem S2E_circuit_lower_bound (solver : AvoidSolver) (n : ℕ) (hn : 16 ≤ n) :
    ∃ m : ℕ, m < 2 ^ n ∧ ∃ decode : Str m → Circuit n (paperSize n),
      Function.Surjective decode ∧
      Set.range (TTGen n m decode) = Set.range (truthTable (n := n) (s := paperSize n)) ∧
      ∀ C : Circuit n (paperSize n), truthTable C ≠ solver.A (TTGen n m decode) := by
  obtain ⟨m, hm, encode, hinj⟩ := paper_encoding n hn
  have hsurj : Function.Surjective (Function.invFun encode) := Function.invFun_surjective hinj
  refine ⟨m, hm, Function.invFun encode, hsurj, ?_,
    no_circuit_computes_avoid_output solver hm _ hsurj⟩
  ext y
  constructor
  · rintro ⟨enc, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨C, rfl⟩
    obtain ⟨enc, henc⟩ := hsurj C
    refine ⟨enc, ?_⟩
    show truthTable (Function.invFun encode enc) = truthTable C
    rw [henc]

/-- The earlier parameter choice `s = ⌊2^n/(3n)⌋`, `n ≥ 5`, of the first Lean draft. -/
theorem encoding_exists (n : ℕ) (hn : 5 ≤ n) :
    ∃ m : ℕ, m < 2 ^ n ∧
      ∃ encode : Circuit n (2 ^ n / (3 * n)) → Str m, Function.Injective encode := by
  set s := 2 ^ n / (3 * n) with hs
  have hdiv : s * (3 * n) ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) (3 * n)
  have h3 : 3 * n ≤ 2 ^ n := mul_le_two_pow (n₀ := 5) (by norm_num) (by norm_num) n hn
  have h2 : 2 * n ≤ 2 ^ n := by omega
  have hspos : 0 < s := Nat.div_pos h3 (by omega)
  have h3s : 3 * s ≤ 2 ^ n := by nlinarith
  have h4 : 4 * (n + s) ≤ 2 ^ (n + 2) := by rw [pow_add]; omega
  refine ⟨2 * (n + 2) * s, ?_, exists_injective_encoding (card_circuit_le h4)⟩
  calc 2 * (n + 2) * s < 3 * n * s := by
        apply Nat.mul_lt_mul_of_pos_right _ hspos; omega
    _ = s * (3 * n) := by ring
    _ ≤ 2 ^ n := hdiv

theorem S2E_circuit_lower_bound_three (solver : AvoidSolver) (n : ℕ) (hn : 5 ≤ n) :
    ∃ m : ℕ, m < 2 ^ n ∧ ∃ decode : Str m → Circuit n (2 ^ n / (3 * n)),
      Function.Surjective decode ∧
      ∀ C : Circuit n (2 ^ n / (3 * n)), truthTable C ≠ solver.A (TTGen n m decode) := by
  obtain ⟨m, hm, encode, hinj⟩ := encoding_exists n hn
  have hsurj : Function.Surjective (Function.invFun encode) := Function.invFun_surjective hinj
  exact ⟨m, hm, Function.invFun encode, hsurj,
    no_circuit_computes_avoid_output solver hm _ hsurj⟩

end RangeAvoidanceReduction

namespace SuccinctRangeAvoidance

open RangeAvoidanceReduction

/-- The truth table `{0,1}^(2^n)` of a succinctly given string `g enc : {0,1}^n → {0,1}`. -/
def expandSuccinct {m n : ℕ} (g : Str m → Str n → Bool) : Str m → Str (2 ^ n) :=
  fun enc i => g enc (inputEquiv n i)

/-- A succinct Range Avoidance solver. -/
structure SuccinctAvoidSolver where
  A : {m n : ℕ} → (Str m → Str n → Bool) → Str (2 ^ n)
  correct : ∀ {m n : ℕ} (g : Str m → Str n → Bool),
    m < 2 ^ n → A g ∉ Set.range (expandSuccinct g)

/-- Succinct Avoid solvers exist, so the hypothesis is not vacuous. -/
noncomputable def classicalSuccinctSolver : SuccinctAvoidSolver where
  A := fun {m n} g => if h : m < 2 ^ n then (exists_not_mem_range (expandSuccinct g) h).choose
    else fun _ => false
  correct := by
    intro m n g h
    simp only [dif_pos h]
    exact (exists_not_mem_range (expandSuccinct g) h).choose_spec

theorem SuccinctAvoidSolver.nonempty : Nonempty SuccinctAvoidSolver :=
  ⟨classicalSuccinctSolver⟩

def succinctTTGen {s : ℕ} (n m : ℕ) (decode : Str m → Circuit n s) : Str m → Str n → Bool :=
  fun enc x => eval (decode enc) x

/-- `8 n^j < 2^n` for all large `n`. -/
theorem eventually_poly_lt_two_pow (j : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 8 * n ^ j < 2 ^ n := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) j (r := 2) (by norm_num)
  have h2 := h.def (c := (1 / 16 : ℝ)) (by norm_num)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h2
  refine ⟨n₀, fun n hn => ?_⟩
  have e1 : ‖(n : ℝ) ^ j‖ = (n : ℝ) ^ j := Real.norm_of_nonneg (by positivity)
  have e2 : ‖(2 : ℝ) ^ n‖ = (2 : ℝ) ^ n := Real.norm_of_nonneg (by positivity)
  have hb : ‖(n : ℝ) ^ j‖ ≤ 1 / 16 * ‖(2 : ℝ) ^ n‖ := hn₀ n hn
  rw [e1, e2] at hb
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hr : (8 * (n : ℝ) ^ j) < 2 ^ n := by nlinarith
  exact_mod_cast hr

/-- For each `k`, circuits of size `n^k` have an injective encoding into fewer than `2^n` bits for
all large `n`. (This replaces the `sorry` of the first Lean draft.) -/
theorem poly_encoding_exists (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ m : ℕ, m < 2 ^ n ∧
        ∃ encode : Circuit n (n ^ k) → Str m, Function.Injective encode := by
  obtain ⟨n₁, hn₁⟩ := eventually_poly_lt_two_pow (2 * k + 1)
  refine ⟨max 1 n₁, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hpos : 0 < n := hn1
  set s := n ^ k with hs
  have hlt : n + s < 2 ^ (n + s) := Nat.lt_two_pow_self
  have h4 : 4 * (n + s) ≤ 2 ^ (n + s + 2) := by rw [pow_add]; omega
  refine ⟨2 * (n + s + 2) * s, ?_, exists_injective_encoding (card_circuit_le h4)⟩
  have e1 : 1 ≤ n ^ (k + 1) := Nat.one_le_pow _ _ hpos
  have e2 : n ≤ n ^ (k + 1) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (k + 1) := Nat.pow_le_pow_right hpos (by omega)
  have e3 : s ≤ n ^ (k + 1) := Nat.pow_le_pow_right hpos (by omega)
  have e4 : 2 * (n + s + 2) ≤ 8 * n ^ (k + 1) := by omega
  calc 2 * (n + s + 2) * s ≤ 8 * n ^ (k + 1) * s := Nat.mul_le_mul e4 le_rfl
    _ = 8 * n ^ (2 * k + 1) := by rw [hs]; ring
    _ < 2 ^ n := hn₁ n (le_trans (le_max_right _ _) hn)

/-- Succinct analogue: a succinct Avoid solver yields, for each `k` and all large `n`, a language at
length `n` that no circuit of size `n^k` computes. -/
theorem NP_circuit_lower_bound_from_succinct_avoid (solver : SuccinctAvoidSolver) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ, m < 2 ^ n ∧ ∃ decode : Str m → Circuit n (n ^ k),
      Function.Surjective decode ∧
      ¬ ∃ C : Circuit n (n ^ k), ∀ x : Str n,
          eval C x = solver.A (succinctTTGen n m decode) ((inputEquiv n).symm x) := by
  obtain ⟨n₀, hn₀⟩ := poly_encoding_exists k
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨m, hm, encode, hinj⟩ := hn₀ n hn
  have hsurj : Function.Surjective (Function.invFun encode) := Function.invFun_surjective hinj
  refine ⟨m, hm, Function.invFun encode, hsurj, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨enc, henc⟩ := hsurj C
  apply solver.correct (succinctTTGen n m (Function.invFun encode)) hm
  refine ⟨enc, ?_⟩
  funext i
  show eval (Function.invFun encode enc) (inputEquiv n i) = _
  rw [henc, hC, Equiv.symm_apply_apply]

end SuccinctRangeAvoidance
