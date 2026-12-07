import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas

/-! First-row extensions and pointwise lower bounds for OEIS A116473. -/

namespace A116473FirstRow

open BigOperators

private def shiftRows : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (p.1 + 1, p.2)
  inj' := by
    rintro ⟨i, j⟩ ⟨k, l⟩ e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨Nat.add_right_cancel e.1, e.2⟩

@[simp] private theorem shiftRows_apply (p : ℕ × ℕ) : shiftRows p = (p.1 + 1, p.2) := rfl

noncomputable def dropFirstRow (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage shiftRows shiftRows.injective.injOn
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨k, l⟩ e hp
    simp only [Finset.mem_coe, Finset.mem_preimage, shiftRows_apply,
      YoungDiagram.mem_cells] at hp ⊢
    exact μ.up_left_mem (Nat.add_le_add_right e.1 1) e.2 hp

@[simp] theorem mem_dropFirstRow {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropFirstRow μ ↔ (i + 1, j) ∈ μ := by
  change (i, j) ∈ μ.cells.preimage shiftRows shiftRows.injective.injOn ↔ _
  simp

theorem rowLen_mono {ν μ : YoungDiagram} (h : ν ≤ μ) (i : ℕ) :
    ν.rowLen i ≤ μ.rowLen i := by
  apply Nat.le_of_not_gt
  intro hl
  have hx : (i, μ.rowLen i) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hl
  exact (lt_irrefl _ : ¬ μ.rowLen i < μ.rowLen i)
    (YoungDiagram.mem_iff_lt_rowLen.mp (h hx))

/-- Prepend a first row at least as wide as `μ`. -/
def prependRow (w : ℕ) (μ : YoungDiagram) (hw : μ.rowLen 0 ≤ w) : YoungDiagram where
  cells := ({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows
  isLowerSet := by
    rintro ⟨k, l⟩ ⟨i, j⟩ h hk
    change (k, l) ∈ ({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows at hk
    change (i, j) ∈ ({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hk with htop | hbottom
    · obtain ⟨hr, hc⟩ := Finset.mem_product.mp htop
      have hk0 : k = 0 := Finset.mem_singleton.mp hr
      have hi : i = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ h.1)
      exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi,
        Finset.mem_range.mpr (lt_of_le_of_lt h.2 (Finset.mem_range.mp hc))⟩)
    · obtain ⟨⟨k', l'⟩, hkl, e⟩ := Finset.mem_map.mp hbottom
      simp only [shiftRows_apply, Prod.mk.injEq] at e
      have hrow : l' < μ.rowLen k' := YoungDiagram.mem_iff_lt_rowLen.mp hkl
      have hc : j ≤ l' := e.2 ▸ h.2
      cases i with
      | zero =>
        exact Or.inl (Finset.mem_product.mpr ⟨by simp, Finset.mem_range.mpr
          ((lt_of_le_of_lt hc hrow).trans_le ((μ.rowLen_anti 0 k' (Nat.zero_le _)).trans hw))⟩)
      | succ i =>
        have hr : i ≤ k' := by have hk' := h.1; simpa [← e.1] using hk'
        exact Or.inr (Finset.mem_map.mpr ⟨(i, j), μ.up_left_mem hr hc hkl, rfl⟩)

@[simp] theorem mem_prependRow_zero {μ : YoungDiagram} {w j : ℕ} {hw : μ.rowLen 0 ≤ w} :
    (0, j) ∈ prependRow w μ hw ↔ j < w := by
  change (0, j) ∈ (({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows) ↔ _
  simp [Finset.mem_map]

@[simp] theorem mem_prependRow_succ {μ : YoungDiagram} {w i j : ℕ} {hw : μ.rowLen 0 ≤ w} :
    (i + 1, j) ∈ prependRow w μ hw ↔ (i, j) ∈ μ := by
  change (i + 1, j) ∈ (({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows) ↔ _
  simp [Finset.mem_map, Prod.exists]

@[simp] theorem rowLen_prependRow (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    (prependRow w μ hw).rowLen 0 = w := by
  apply le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have hm : (0, w) ∈ prependRow w μ hw := YoungDiagram.mem_iff_lt_rowLen.mpr h
    simp at hm
  · apply Nat.le_of_not_gt
    intro h
    have hm : (0, (prependRow w μ hw).rowLen 0) ∈ prependRow w μ hw := mem_prependRow_zero.mpr h
    simp [YoungDiagram.mem_iff_lt_rowLen] at hm

@[simp] theorem dropFirstRow_prependRow (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    dropFirstRow (prependRow w μ hw) = μ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp

theorem le_prependRow_iff {ν μ : YoungDiagram} {w : ℕ} {hw : μ.rowLen 0 ≤ w} :
    ν ≤ prependRow w μ hw ↔ ν.rowLen 0 ≤ w ∧ dropFirstRow ν ≤ μ := by
  constructor
  · intro h
    refine ⟨by simpa using rowLen_mono h 0, ?_⟩
    rintro ⟨i, j⟩ hp
    exact mem_prependRow_succ.mp (h (mem_dropFirstRow.mp hp))
  · rintro ⟨hw', ht⟩ ⟨i, j⟩ hp
    cases i with
    | zero => exact mem_prependRow_zero.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hp).trans_le hw')
    | succ i => exact mem_prependRow_succ.mpr (ht (mem_dropFirstRow.mpr hp))

theorem prepend_dropFirstRow {μ : YoungDiagram} {w : ℕ}
    (he : μ.rowLen 0 = w) (hw : (dropFirstRow μ).rowLen 0 ≤ w) :
    prependRow w (dropFirstRow μ) hw = μ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  cases i with
  | zero => simp [YoungDiagram.mem_iff_lt_rowLen, he]
  | succ i => simp

theorem subdiagrams_finite (μ : YoungDiagram) : (Set.Iic μ).Finite := by
  exact (μ.cells.powerset.finite_toSet).of_injOn
    (fun ν hν => Finset.mem_powerset.mpr hν)
    (fun ν _ τ _ h => YoungDiagram.ext h)

noncomputable def subdiagramCount (μ : YoungDiagram) : ℕ := (Set.Iic μ).ncard

/-- Increasing the width of a new first row adds one subdiagram for each tail subdiagram. -/
theorem subdiagramCount_prependRow_succ (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    subdiagramCount (prependRow (w + 1) μ (hw.trans (Nat.le_succ w))) =
      subdiagramCount (prependRow w μ hw) + subdiagramCount μ := by
  let fresh : Set YoungDiagram := {ν | ν.rowLen 0 = w + 1 ∧ dropFirstRow ν ≤ μ}
  have hset : Set.Iic (prependRow (w + 1) μ (hw.trans (Nat.le_succ w))) =
      Set.Iic (prependRow w μ hw) ∪ fresh := by
    ext ν
    simp only [Set.mem_Iic, Set.mem_union, fresh, Set.mem_ofPred_eq, le_prependRow_iff]
    constructor
    · rintro ⟨hwidth, ht⟩
      rcases Nat.lt_or_ge w (ν.rowLen 0) with hwide | hsmall
      · exact Or.inr ⟨by omega, ht⟩
      · exact Or.inl ⟨hsmall, ht⟩
    · rintro (⟨hs, ht⟩ | ⟨he, ht⟩)
      · exact ⟨hs.trans (Nat.le_succ w), ht⟩
      · exact ⟨he.le, ht⟩
  have hf : fresh.Finite := (subdiagrams_finite _).subset (by rw [hset]; exact Set.subset_union_right)
  have hd : Disjoint (Set.Iic (prependRow w μ hw)) fresh := by
    refine Set.disjoint_left.mpr fun ν hν hn => ?_
    have hsmall := (le_prependRow_iff.mp hν).1
    have hlarge := hn.1
    omega
  have hc : (Set.Iic μ).ncard = fresh.ncard := by
    let widen (ν : Set.Iic μ) : {ν : YoungDiagram // ν.rowLen 0 ≤ w + 1} :=
      ⟨ν.1, (rowLen_mono ν.2 0).trans (hw.trans (Nat.le_succ w))⟩
    apply Set.ncard_congr'
    refine
      { toFun := fun ν => ⟨prependRow (w + 1) ν.1 (widen ν).2, by
          refine ⟨rowLen_prependRow _ _, ?_⟩
          rw [dropFirstRow_prependRow]
          exact ν.2⟩
        invFun := fun ν => ⟨dropFirstRow ν.1, ν.2.2⟩
        left_inv := fun ν => Subtype.ext (dropFirstRow_prependRow _ (widen ν).2)
        right_inv := fun ν => Subtype.ext (prepend_dropFirstRow ν.2.1
          (widen ⟨dropFirstRow ν.1, ν.2.2⟩).2) }
  unfold subdiagramCount
  rw [hset, Set.ncard_union_eq hd (subdiagrams_finite _) hf, ← hc]

/-- Widening the first row by `k` gives an affine family of subdiagram counts. -/
theorem subdiagramCount_prependRow_add (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) (k : ℕ) :
    subdiagramCount (prependRow (w + k) μ (hw.trans (Nat.le_add_right w k))) =
      subdiagramCount (prependRow w μ hw) + k * subdiagramCount μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    change subdiagramCount (prependRow ((w + k) + 1) μ
      ((hw.trans (Nat.le_add_right w k)).trans (Nat.le_succ (w + k)))) = _
    rw [subdiagramCount_prependRow_succ μ (hw.trans (Nat.le_add_right w k)),
      ih, Nat.succ_mul, ← Nat.add_assoc]

/-- Retain just the first `w` columns of a diagram. -/
def capWidth (w : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filter fun p => p.2 < w
  isLowerSet := by
    intro y x h hy
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hy ⊢
    exact ⟨μ.up_left_mem h.1 h.2 hy.1, h.2.trans_lt hy.2⟩

@[simp] theorem mem_capWidth {μ : YoungDiagram} {w i j : ℕ} :
    (i, j) ∈ capWidth w μ ↔ (i, j) ∈ μ ∧ j < w := by
  change (i, j) ∈ μ.cells.filter _ ↔ _
  simp

private theorem eq_of_lt_iff_lt {a b : ℕ} (h : ∀ j, j < a ↔ j < b) : a = b := by
  apply le_antisymm
  · exact Nat.le_of_not_gt fun hb => (lt_irrefl _) ((h b).mp hb)
  · exact Nat.le_of_not_gt fun ha => (lt_irrefl _) ((h a).mpr ha)

@[simp] theorem rowLen_capWidth (μ : YoungDiagram) (w i : ℕ) :
    (capWidth w μ).rowLen i = min (μ.rowLen i) w := by
  apply eq_of_lt_iff_lt
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_capWidth, YoungDiagram.mem_iff_lt_rowLen, lt_min_iff]

theorem le_capWidth_iff {ν μ : YoungDiagram} {w : ℕ} :
    ν ≤ capWidth w μ ↔ ν ≤ μ ∧ ν.rowLen 0 ≤ w := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases p with ⟨i, j⟩
      exact (mem_capWidth.mp (h hp)).1
    · have h0 := rowLen_mono h 0
      rw [rowLen_capWidth] at h0
      exact h0.trans (min_le_right _ _)
  · rintro ⟨hν, hw⟩ ⟨i, j⟩ hp
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp hp
    exact mem_capWidth.mpr ⟨hν hp,
      hj.trans_le ((ν.rowLen_anti 0 i (Nat.zero_le _)).trans hw)⟩

theorem capWidth_eq_self {μ : YoungDiagram} {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    capWidth w μ = μ := by
  exact le_antisymm (fun p hp => by rcases p with ⟨i, j⟩; exact (mem_capWidth.mp hp).1)
    (le_capWidth_iff.mpr ⟨le_rfl, hw⟩)

theorem capWidth_prepend {μ : YoungDiagram} {w : ℕ} (hw : μ.rowLen 0 ≤ w) (k : ℕ) :
    capWidth k (prependRow w μ hw) = prependRow (min k w) (capWidth k μ)
      (by rw [rowLen_capWidth]; exact min_le_min_right _ hw |>.trans (le_of_eq (min_comm _ _))) := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  cases i with
  | zero => simp [and_comm]
  | succ i => simp

@[simp] theorem capWidth_capWidth (k w : ℕ) (μ : YoungDiagram) :
    capWidth k (capWidth w μ) = capWidth (min k w) μ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp [and_assoc, and_comm]

private noncomputable def subdiagrams_prependRow_equiv (μ : YoungDiagram) {w : ℕ}
    (hw : μ.rowLen 0 ≤ w) :
    Set.Iic (prependRow w μ hw) ≃ Σ k : Fin (w + 1), Set.Iic (capWidth k.val μ) := by
  let capSub (k : Fin (w + 1)) := Set.Iic (capWidth k.val μ)
  have tail_under (ν : Set.Iic (prependRow w μ hw)) :
      dropFirstRow ν.1 ≤ capWidth (ν.1.rowLen 0) μ := by
    apply le_capWidth_iff.mpr
    refine ⟨(le_prependRow_iff.mp ν.2).2, ?_⟩
    apply Nat.le_of_not_gt
    intro h
    have cell : (0, ν.1.rowLen 0) ∈ dropFirstRow ν.1 :=
      YoungDiagram.mem_iff_lt_rowLen.mpr h
    have top := ν.1.up_left_mem (by decide : 0 ≤ 1) le_rfl (mem_dropFirstRow.mp cell)
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp top)
  have fit (p : Σ k, capSub k) : p.2.1.rowLen 0 ≤ p.1.val :=
    (le_capWidth_iff.mp p.2.2).2
  exact
    { toFun := fun ν => ⟨⟨ν.1.rowLen 0, Nat.lt_succ_of_le (le_prependRow_iff.mp ν.2).1⟩,
        ⟨dropFirstRow ν.1, tail_under ν⟩⟩
      invFun := fun p => ⟨prependRow p.1.val p.2.1 (fit p), le_prependRow_iff.mpr
        ⟨by rw [rowLen_prependRow]; exact Nat.le_of_lt_succ p.1.isLt,
          by rw [dropFirstRow_prependRow]; exact (le_capWidth_iff.mp p.2.2).1⟩⟩
      left_inv := fun ν => Subtype.ext (prepend_dropFirstRow rfl
        (le_capWidth_iff.mp (tail_under ν)).2)
      right_inv := by
        rintro ⟨k, τ⟩
        have hwidth : (prependRow k.val τ.1 (fit ⟨k, τ⟩)).rowLen 0 = k.val :=
          rowLen_prependRow _ _
        refine Sigma.ext (Fin.ext hwidth) ?_
        refine (Subtype.heq_iff_coe_eq (fun x => ?_)).2 ?_
        · change x ≤ capWidth ((prependRow k.val τ.1 (fit ⟨k, τ⟩)).rowLen 0) μ ↔
            x ≤ capWidth k.val μ
          rw [hwidth]
        · exact dropFirstRow_prependRow _ (fit ⟨k, τ⟩) }

/-- Count by the possible first-row widths, including the empty first row. -/
theorem subdiagramCount_prependRow_sum (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    subdiagramCount (prependRow w μ hw) =
      ∑ k ∈ Finset.range (w + 1), subdiagramCount (capWidth k μ) := by
  let (k : Fin (w + 1)) : Finite (Set.Iic (capWidth k.val μ)) := (subdiagrams_finite _).to_subtype
  let equiv := subdiagrams_prependRow_equiv μ hw
  change Nat.card (Set.Iic (prependRow w μ hw)) = _
  rw [Nat.card_congr equiv, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range
    (fun k => subdiagramCount (capWidth k μ))]
  rfl

theorem capWidth_bot (w : ℕ) : capWidth w ⊥ = ⊥ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp

@[simp] theorem subdiagramCount_bot : subdiagramCount ⊥ = 1 := by
  simp [subdiagramCount]

/-- Construct a diagram from row bounds. Any bound above the preceding row is clipped. -/
def fromRows : List ℕ → YoungDiagram
  | [] => ⊥
  | w :: rows => prependRow w (capWidth w (fromRows rows))
      (by rw [rowLen_capWidth]; exact min_le_right _ _)

theorem capWidth_fromRows_cons (cap w : ℕ) (rows : List ℕ) :
    capWidth cap (fromRows (w :: rows)) = prependRow (min cap w)
      (capWidth (min cap w) (fromRows rows))
      (by rw [rowLen_capWidth]; exact min_le_right _ _) := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  cases i with
  | zero => simp [fromRows, and_comm]
  | succ i => simp [fromRows, and_assoc, and_comm]

/-- Count bounded rows directly, without enumerating finite sets of boxes. -/
def countRows (cap : ℕ) : List ℕ → ℕ
  | [] => 1
  | w :: rows => ∑ j ∈ Finset.range (min cap w + 1), countRows j rows

theorem subdiagramCount_capWidth_fromRows (rows : List ℕ) (cap : ℕ) :
    subdiagramCount (capWidth cap (fromRows rows)) = countRows cap rows := by
  induction rows generalizing cap with
  | nil => simp [fromRows, countRows, capWidth_bot]
  | cons w rows ih =>
    rw [capWidth_fromRows_cons, subdiagramCount_prependRow_sum, countRows]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [capWidth_capWidth, min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), ih]

@[simp] theorem rowLen_fromRows_cons (w : ℕ) (rows : List ℕ) :
    (fromRows (w :: rows)).rowLen 0 = w := by
  unfold fromRows
  exact rowLen_prependRow _ _

theorem subdiagramCount_fromRows_cons (w : ℕ) (rows : List ℕ) :
    subdiagramCount (fromRows (w :: rows)) = countRows w (w :: rows) := by
  rw [← subdiagramCount_capWidth_fromRows, capWidth_eq_self (rowLen_fromRows_cons w rows).le]

@[simp] theorem rowLen_bot : (⊥ : YoungDiagram).rowLen 0 = 0 := by
  apply eq_of_lt_iff_lt
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  simp

@[simp] theorem rowLen_fromRows (rows : List ℕ) : (fromRows rows).rowLen 0 = rows.headD 0 := by
  cases rows <;> simp [fromRows]

theorem subdiagramCount_fromRows (rows : List ℕ) :
    subdiagramCount (fromRows rows) = countRows (rows.headD 0) rows := by
  cases rows with
  | nil => simp [fromRows, countRows]
  | cons w rows => exact subdiagramCount_fromRows_cons w rows

theorem rowIndex_lt_length {rows : List ℕ} {i j : ℕ} (h : (i, j) ∈ fromRows rows) :
    i < rows.length := by
  induction rows generalizing i with
  | nil => exact False.elim (YoungDiagram.notMem_bot _ h)
  | cons w rows ih =>
    cases i with
    | zero => simp
    | succ i =>
      change (i + 1, j) ∈ prependRow w (capWidth w (fromRows rows)) _ at h
      exact Nat.succ_lt_succ (ih (mem_capWidth.mp (mem_prependRow_succ.mp h)).1)

theorem colLen_prependRow_fromRows (rows : List ℕ) {w : ℕ} (hw : (fromRows rows).rowLen 0 ≤ w) :
    (prependRow w (fromRows rows) hw).colLen 0 ≤ rows.length + 1 := by
  apply Nat.le_of_not_gt
  intro hc
  have h : (rows.length + 1, 0) ∈ prependRow w (fromRows rows) hw :=
    YoungDiagram.mem_iff_lt_colLen.mpr hc
  exact (lt_irrefl _) (rowIndex_lt_length (mem_prependRow_succ.mp h))

private def partialSums (padding sum : ℕ) : List ℕ → List ℕ
  | [] => List.replicate padding sum
  | a :: as => (sum + a) :: partialSums padding (sum + a) as

private theorem partialSums_eq (l : List ℕ) (padding sum : ℕ) :
    partialSums padding sum l =
      (l.scanl (· + ·) sum).drop 1 ++ List.replicate padding (l.foldl (· + ·) sum) := by
  induction l generalizing sum with
  | nil => simp [partialSums]
  | cons a as ih =>
    simp only [partialSums, List.scanl_cons, List.drop_succ_cons, List.drop_zero, List.foldl_cons]
    rw [ih]
    cases hs : as.scanl (· + ·) (sum + a) with
    | nil => exact False.elim (List.scanl_ne_nil hs)
    | cons b bs =>
      have hb : b = sum + a := by
        have hh : (as.scanl (· + ·) (sum + a)).head? = some (sum + a) := List.head?_scanl
        rw [hs] at hh
        exact Option.some.inj hh
      simp [hb]

/-- Compute the counts for all widths up to the cap with one prefix-sum pass per row. -/
private def countTable (cap : ℕ) : List ℕ → List ℕ
  | [] => List.replicate (cap + 1) 1
  | w :: rows => partialSums (cap - min cap w) 0 (countTable (min cap w) rows)

private theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
                 simp

private theorem countTable_eq (rows : List ℕ) (cap : ℕ) :
    countTable cap rows = (List.range (cap + 1)).map (fun j => countRows j rows) := by
  induction rows generalizing cap with
  | nil =>
    apply List.ext_getElem
    · simp [countTable]
    · intro i hi _
      simp [countTable, countRows]
  | cons w rows ih =>
    let u := min cap w
    let lower := (List.range (u + 1)).map (fun j => countRows j rows)
    let sums := lower.scanl (· + ·) 0
    have hu : u ≤ cap := min_le_left _ _
    have hlen : sums.length = u + 2 := by simp [sums, lower]
    have hdlen : (sums.drop 1).length = u + 1 := by simp [hlen]
    rw [countTable, partialSums_eq, ih]
    change sums.drop 1 ++ List.replicate (cap - u) (lower.foldl (· + ·) 0) = _
    apply List.ext_getElem
    · simp only [List.length_append, hdlen, List.length_replicate, List.length_map, List.length_range]
      omega
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, countRows]
      by_cases hiu : i ≤ u
      · have hx : i < (sums.drop 1).length := by omega
        have hw : i ≤ w := hiu.trans (min_le_right cap w)
        have t : min (i + 1) (u + 1) = i + 1 := Nat.min_eq_left (Nat.succ_le_succ hiu)
        rw [List.getElem_append_left hx, List.getElem_drop]
        simp only [sums, List.getElem_scanl, Nat.add_comm 1 i, ← List.sum_eq_foldl_nat, lower,
          ← List.map_take, List.take_range, t, Nat.min_eq_left hw, list_sum_range]
      · have hx : (sums.drop 1).length ≤ i := by omega
        have hiCap : i ≤ cap := by simpa using hi'
        have eu : min i w = u := by omega
        rw [List.getElem_append_right hx, List.getElem_replicate]
        simp only [← List.sum_eq_foldl_nat, lower, list_sum_range, eu]

private def fastCount (cap : ℕ) (rows : List ℕ) : ℕ :=
  (countTable cap rows)[cap]?.getD 0

private theorem fastCount_eq (cap : ℕ) (rows : List ℕ) : fastCount cap rows = countRows cap rows := by
  rw [fastCount, countTable_eq]
  simp

/-! A finite certificate that two nonempty tails suffice to cover every residue class. -/

private structure Family where
  rows : List ℕ
  width : ℕ
  base : ℕ
  step : ℕ
  deriving DecidableEq

private def Family.Valid (threshold : ℕ) (f : Family) : Prop :=
  f.rows.headD 0 ≤ f.width ∧ f.rows.length + 1 < f.width ∧
  fastCount (f.rows.headD 0) f.rows = f.step ∧
  fastCount f.width (f.width :: f.rows) = f.base ∧
  f.base ≤ threshold

private instance (threshold : ℕ) (f : Family) : Decidable (f.Valid threshold) := by
  unfold Family.Valid
  infer_instance

private def seed : Family := ⟨[], 2, 3, 1⟩

private def certificate : List Family := [
  ⟨[1], 3, 7, 2⟩, ⟨[2], 3, 9, 3⟩, ⟨[1,1], 4, 13, 3⟩, ⟨[3], 3, 10, 4⟩,
  ⟨[7], 7, 36, 8⟩, ⟨[2,2,1], 5, 41, 9⟩, ⟨[2,1], 4, 19, 5⟩, ⟨[4], 4, 15, 5⟩,
  ⟨[1,1,1,1], 6, 31, 5⟩, ⟨[3,1,1], 5, 42, 10⟩, ⟨[1,1,1], 5, 21, 4⟩,
  ⟨[2,2,1,1,1,1], 8, 134, 18⟩, ⟨[2,2], 4, 22, 6⟩, ⟨[6,5,4,4,1,1], 8, 1568, 360⟩,
  ⟨[5,3,1], 5, 83, 30⟩, ⟨[2,2,2,2,1], 7, 127, 20⟩, ⟨[5,1], 5, 36, 11⟩,
  ⟨[2,1,1,1,1], 7, 73, 11⟩, ⟨[6,3], 6, 74, 22⟩, ⟨[7,1,1], 7, 92, 22⟩,
  ⟨[3,1,1,1,1,1,1], 9, 178, 22⟩, ⟨[10], 10, 66, 11⟩,
  ⟨[1,1,1,1,1,1,1,1,1,1], 12, 133, 11⟩, ⟨[7,5], 7, 116, 33⟩,
  ⟨[7,3,1], 7, 164, 44⟩, ⟨[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], 20, 1901, 99⟩,
  ⟨[23,15], 23, 2480, 264⟩, ⟨[6,4,2], 6, 163, 55⟩,
  ⟨[3,2,1,1,1,1,1,1,1], 11, 434, 44⟩, ⟨[2,2,2,2,2,2,2,1], 10, 406, 44⟩,
  ⟨[3,2,2,2,2,2,1,1,1], 11, 852, 88⟩, ⟨[2,1,1,1], 6, 51, 9⟩,
  ⟨[8], 8, 45, 9⟩, ⟨[7,7], 7, 120, 36⟩]

private def Family.matches (f : Family) (n : ℕ) : Bool :=
  n % f.step == f.base % f.step

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem certificate_valid_check :
    (seed :: certificate).all (fun f => decide (f.Valid 2480)) = true := by decide +kernel

private theorem certificate_valid {f : Family} (hf : f ∈ seed :: certificate) : f.Valid 2480 := by
  have h := List.all_eq_true.mp certificate_valid_check f hf
  exact of_decide_eq_true h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem certificate_distinct :
    ((seed :: certificate).map (fun f => (fromRows f.rows).cells)).Nodup := by decide +kernel

private theorem certificate_period {f : Family} (hf : f ∈ certificate) : f.step ∣ 3960 := by
  have h : certificate.all (fun f => decide (f.step ∣ 3960)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

private def exceptions : List ℕ := [8, 38, 56, 128, 200, 218, 248, 272, 308, 344]

private def coarse : List Family := certificate.filter (fun f => decide (f.step ∣ 360))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem coarse_check : (List.range 360).all (fun r =>
    exceptions.contains r || decide (2 ≤ (coarse.filter (·.matches r)).length)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem refined_check : exceptions.all (fun r => (List.range 11).all (fun j =>
    decide (2 ≤ (certificate.filter (·.matches (r + 360 * j))).length))) = true := by
  decide +kernel

private theorem coverage (n : ℕ) : 2 ≤ (certificate.filter (·.matches n)).length := by
  let r := n % 360
  have hr : r ∈ List.range 360 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  by_cases h : r ∈ exceptions
  · have hj : (n % 3960) / 360 ∈ List.range 11 := by
      apply List.mem_range.mpr
      have hlt : n % 3960 < 3960 := Nat.mod_lt _ (by decide)
      omega
    have he := List.all_eq_true.mp (List.all_eq_true.mp refined_check r h) _ hj
    have hh : r + 360 * ((n % 3960) / 360) = n % 3960 := by
      simpa only [r, Nat.mod_mod_of_dvd _ (show 360 ∣ 3960 by decide)] using
        Nat.mod_add_div (n % 3960) 360
    rw [hh] at he
    have hm : certificate.filter (·.matches (n % 3960)) = certificate.filter (·.matches n) := by
      apply List.filter_congr
      intro f hf
      rw [Family.matches, Family.matches, Nat.mod_mod_of_dvd _ (certificate_period hf)]
    rw [hm] at he
    exact of_decide_eq_true he
  · have hc := List.all_eq_true.mp coarse_check r hr
    have hfalse : exceptions.contains r = false := by simpa using h
    rw [hfalse, Bool.false_or] at hc
    have hm : coarse.filter (·.matches r) = coarse.filter (·.matches n) := by
      apply List.filter_congr
      intro f hf
      have hd : f.step ∣ 360 := of_decide_eq_true (List.mem_filter.mp hf).2
      simp only [Family.matches, r, Nat.mod_mod_of_dvd _ hd]
    rw [hm] at hc
    have hsub : List.Sublist coarse certificate := List.filter_sublist
    exact (of_decide_eq_true hc).trans (hsub.filter _).length_le

private def selected (families : List Family) (n : ℕ) : List Family := seed :: families.filter (·.matches n)

private theorem selected_sublist (families : List Family) (n : ℕ) :
    List.Sublist (selected families n) (seed :: families) :=
  List.filter_sublist.cons_cons _

private theorem selected_matches {families : List Family} {n : ℕ} {f : Family}
    (hf : f ∈ selected families n) : f.matches n = true := by
  rcases List.mem_cons.mp hf with rfl | hf
  · simp [Family.matches, seed, Nat.mod_one]
  · exact (List.mem_filter.mp hf).2

private def Family.diagram (n : ℕ) (f : Family) {threshold : ℕ} (hf : f.Valid threshold) : YoungDiagram :=
  prependRow (f.width + (n - f.base) / f.step) (fromRows f.rows)
    ((rowLen_fromRows _).le.trans (hf.1.trans (Nat.le_add_right _ _)))

private theorem Family.diagram_count {n threshold : ℕ} {f : Family} (hf : f.Valid threshold) (hn : threshold ≤ n)
    (hm : f.matches n = true) : subdiagramCount (f.diagram n hf) = n := by
  have hw : (fromRows f.rows).rowLen 0 ≤ f.width := (rowLen_fromRows _).le.trans hf.1
  have hbase : subdiagramCount (prependRow f.width (fromRows f.rows) hw) = f.base := by
    have hd : fromRows (f.width :: f.rows) = prependRow f.width (fromRows f.rows) hw := by
      change prependRow f.width (capWidth f.width (fromRows f.rows)) _ = _
      congr 1
      exact capWidth_eq_self hw
    rw [← hd, subdiagramCount_fromRows_cons, ← fastCount_eq, hf.2.2.2.1]
  have hb : f.base ≤ n := hf.2.2.2.2.trans hn
  have hmod : f.base ≡ n [MOD f.step] :=
    (beq_iff_eq.mp hm : n % f.step = f.base % f.step).symm
  have hdvd := (Nat.modEq_iff_dvd' hb).mp hmod
  unfold Family.diagram
  rw [subdiagramCount_prependRow_add _ hw, hbase, subdiagramCount_fromRows, ← fastCount_eq, hf.2.2.1,
    Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hb]

private theorem Family.diagram_wide {n threshold : ℕ} {f : Family} (hf : f.Valid threshold) :
    (f.diagram n hf).colLen 0 < (f.diagram n hf).rowLen 0 := by
  unfold Family.diagram
  rw [rowLen_prependRow]
  exact (colLen_prependRow_fromRows f.rows _).trans_lt
    (hf.2.1.trans_le (Nat.le_add_right _ _))

private noncomputable def subdiagramsTransposeEquiv (μ : YoungDiagram) :
    Set.Iic μ.transpose ≃ Set.Iic μ where
  toFun ν := ⟨ν.val.transpose, by simpa using YoungDiagram.transpose_mono ν.property⟩
  invFun ν := ⟨ν.val.transpose, YoungDiagram.transpose_mono ν.property⟩
  left_inv ν := Subtype.ext ν.val.transpose_transpose
  right_inv ν := Subtype.ext ν.val.transpose_transpose

@[simp] theorem subdiagramCount_transpose (μ : YoungDiagram) :
    subdiagramCount μ.transpose = subdiagramCount μ :=
  Set.ncard_congr' (subdiagramsTransposeEquiv μ)

theorem rowLen_succ_le_subdiagramCount (μ : YoungDiagram) : μ.rowLen 0 + 1 ≤ subdiagramCount μ := by
  let : Finite (Set.Iic μ) := (subdiagrams_finite μ).to_subtype
  let oneRow (i : Fin (μ.rowLen 0 + 1)) : Set.Iic μ :=
    ⟨prependRow i.val ⊥ (by simp), by
      intro p hp
      rcases p with ⟨k, l⟩
      cases k with
      | zero =>
        exact YoungDiagram.mem_iff_lt_rowLen.mpr
          ((mem_prependRow_zero.mp hp).trans_le (Nat.le_of_lt_succ i.isLt))
      | succ k =>
        exact False.elim (YoungDiagram.notMem_bot _ (mem_prependRow_succ.mp hp))⟩
  have hi : Function.Injective oneRow := by
    intro i j h
    apply Fin.ext
    simpa [oneRow] using congrArg (fun ν : Set.Iic μ => ν.val.rowLen 0) h
  have hc := Nat.card_le_card_of_injective oneRow hi
  rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, Nat.card_coe_set_eq] at hc
  exact hc

theorem subdiagramCount_fiber_finite (n : ℕ) :
    {μ : YoungDiagram | subdiagramCount μ = n}.Finite := by
  apply ((Finset.range n).product (Finset.range n)).powerset.finite_toSet.of_injOn
    (f := YoungDiagram.cells) _ (fun μ _ ν _ h => YoungDiagram.ext h)
  intro μ hμ
  change subdiagramCount μ = n at hμ
  have hw : μ.rowLen 0 < n := by
    have h := rowLen_succ_le_subdiagramCount μ
    omega
  have hh : μ.colLen 0 < n := by
    have h := rowLen_succ_le_subdiagramCount μ.transpose
    rw [YoungDiagram.rowLen_transpose, subdiagramCount_transpose] at h
    omega
  apply Finset.mem_powerset.mpr
  rintro ⟨i, j⟩ hp
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (((YoungDiagram.mem_iff_lt_colLen.mp hp).trans_le
        (μ.colLen_anti 0 j (Nat.zero_le _))).trans hh),
      Finset.mem_range.mpr (((YoungDiagram.mem_iff_lt_rowLen.mp hp).trans_le
        (μ.rowLen_anti 0 i (Nat.zero_le _))).trans hw)⟩

/-- A family of distinct wide diagrams and their transposes gives twice as many witnesses. -/
theorem twice_card_le_subdiagramCount_fiber {n : ℕ} {ι : Type*} (wide : ι → YoungDiagram)
    (hcount : ∀ i, subdiagramCount (wide i) = n)
    (hwide : ∀ i, (wide i).colLen 0 < (wide i).rowLen 0) (hinj : Function.Injective wide) :
    2 * Nat.card ι ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  let : Finite {μ : YoungDiagram | subdiagramCount μ = n} :=
    (subdiagramCount_fiber_finite n).to_subtype
  let emit (p : Bool × ι) : {μ : YoungDiagram | subdiagramCount μ = n} :=
    ⟨if p.1 then (wide p.2).transpose else wide p.2, by
      cases p.1 <;> simpa using hcount p.2⟩
  have hem : Function.Injective emit := by
    rintro ⟨b, f⟩ ⟨c, g⟩ h
    have he := congrArg Subtype.val h
    cases b <;> cases c
    · exact congrArg (Prod.mk false) (hinj he)
    · change wide f = (wide g).transpose at he
      have hw := hwide f
      rw [he, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose] at hw
      exact False.elim ((not_lt_of_gt (hwide g)) hw)
    · change (wide f).transpose = wide g at he
      have hw := hwide g
      rw [← he, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose] at hw
      exact False.elim ((not_lt_of_gt (hwide f)) hw)
    · change (wide f).transpose = (wide g).transpose at he
      exact congrArg (Prod.mk true) (hinj (by
        simpa only [YoungDiagram.transpose_transpose] using congrArg YoungDiagram.transpose he))
  have hcard := Nat.card_le_card_of_injective emit hem
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_coe_set_eq] at hcard

private theorem count_le_subdiagramCount_fiber {n threshold : ℕ} {families : List Family}
    (hn : threshold ≤ n) (hvalid : ∀ f ∈ seed :: families, Family.Valid threshold f)
    (hdistinct : ((seed :: families).map (fun f => (fromRows f.rows).cells)).Nodup) :
    2 * ((families.filter (·.matches n)).length + 1) ≤
      Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  let choices : Set Family := {f | f ∈ selected families n}
  let valid (f : choices) := hvalid f ((selected_sublist families n).subset f.2)
  let wide (f : choices) := f.1.diagram n (valid f)
  have hinj : Function.Injective wide := by
    intro f g h
    apply Subtype.ext
    apply List.inj_on_of_nodup_map hdistinct
      ((selected_sublist families n).subset f.2) ((selected_sublist families n).subset g.2)
    simpa [wide, Family.diagram] using
      congrArg (fun μ => (dropFirstRow μ).cells) h
  have hlist : (selected families n).Nodup := (selected_sublist families n).nodup
    (hdistinct.of_map (fun f => (fromRows f.rows).cells))
  have hchoices : Nat.card choices = (selected families n).length := by
    have hs : choices = ((selected families n).toFinset : Set Family) := by ext f; simp [choices]
    rw [Nat.card_coe_set_eq, hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup hlist]
  have hcard := twice_card_le_subdiagramCount_fiber wide
    (fun f => Family.diagram_count (valid f) hn (selected_matches f.2))
    (fun f => Family.diagram_wide (valid f)) hinj
  rw [hchoices] at hcard
  simpa only [selected, List.length_cons] using hcard

/-- Every `n ≥ 2480` is the subdiagram count of at least six different Young diagrams. -/
theorem six_le_subdiagramCount_fiber {n : ℕ} (hn : 2480 ≤ n) :
    6 ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  have hcard := count_le_subdiagramCount_fiber hn (fun _ => certificate_valid) certificate_distinct
  have hcov := coverage n
  omega

private def matchAt (families : List Family) (m r : ℕ) : List Family :=
  (families.filter (fun f => decide (f.step ∣ m))).filter (·.matches r)

private theorem matchAt_le (families : List Family) (m n : ℕ) :
    (matchAt families m (n % m)).length ≤ (families.filter (·.matches n)).length := by
  unfold matchAt
  let divisors := families.filter (fun f => decide (f.step ∣ m))
  change (divisors.filter (·.matches (n % m))).length ≤ _
  have he : divisors.filter (·.matches (n % m)) = divisors.filter (·.matches n) := by
    apply List.filter_congr
    intro f hf
    have hd : f.step ∣ m := of_decide_eq_true (List.mem_filter.mp hf).2
    simp only [Family.matches, Nat.mod_mod_of_dvd _ hd]
  rw [he]
  exact ((List.filter_sublist : List.Sublist divisors families).filter _).length_le

private def hasMatches (m r : ℕ) : List Family → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | f :: fs, k + 1 =>
    hasMatches m r fs (if decide (f.step ∣ m) && f.matches r then k else k + 1)

private theorem hasMatches_eq (families : List Family) (m r k : ℕ) :
    hasMatches m r families k = decide (k ≤ (matchAt families m r).length) := by
  induction families generalizing k with
  | nil => cases k <;> simp [hasMatches, matchAt]
  | cons f fs ih =>
    cases k with
    | zero => simp [hasMatches]
    | succ k =>
      cases hr : f.matches r <;> by_cases hd : f.step ∣ m <;>
        simp [hasMatches, hd, hr, ih, matchAt]

/-- A node either has enough matches or splits its congruence class into finer classes. -/
private def checkCover (families : List Family) (target : ℕ) (factor : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, m, r => hasMatches m r families target
  | fuel + 1, m, r =>
    hasMatches m r families target ||
      let d := factor m r
      decide (0 < d) && (List.range d).all (fun j =>
        checkCover families target factor fuel (m * d) (r + m * j))

private theorem checkCover_sound (families : List Family) (target : ℕ) (factor : ℕ → ℕ → ℕ)
    (n fuel m : ℕ) (hm : 0 < m) (h : checkCover families target factor fuel m (n % m) = true) :
    target ≤ (families.filter (·.matches n)).length := by
  induction fuel generalizing m with
  | zero =>
    rw [checkCover, hasMatches_eq] at h
    exact (of_decide_eq_true h).trans (matchAt_le families m n)
  | succ fuel ih =>
    simp only [checkCover, hasMatches_eq, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hpos, hall⟩
    · exact (of_decide_eq_true h).trans (matchAt_le families m n)
    · let d := factor m (n % m)
      have hmd : 0 < m * d := Nat.mul_pos hm (of_decide_eq_true hpos)
      have hj : (n % (m * d)) / m ∈ List.range d :=
        List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by
          simpa only [Nat.mul_comm d m] using Nat.mod_lt n hmd))
      have hr : n % m + m * ((n % (m * d)) / m) = n % (m * d) := by
        simpa only [Nat.mod_mod_of_dvd _ (dvd_mul_right m d)] using Nat.mod_add_div (n % (m * d)) m
      have hs := List.all_eq_true.mp hall _ hj
      rw [hr] at hs
      exact ih (m * d) hmd hs

/-! The threefold cover uses the same counting argument with a finer certificate. -/

private def tripleCertificate : List Family := [
  ⟨[1], 3, 7, 2⟩,
  ⟨[2], 3, 9, 3⟩,
  ⟨[1, 1], 4, 13, 3⟩,
  ⟨[1, 1, 1], 5, 21, 4⟩,
  ⟨[3], 3, 10, 4⟩,
  ⟨[4], 4, 15, 5⟩,
  ⟨[1, 1, 1, 1], 6, 31, 5⟩,
  ⟨[2, 1], 4, 19, 5⟩,
  ⟨[7], 7, 36, 8⟩,
  ⟨[3, 1, 1], 5, 42, 10⟩,
  ⟨[2, 2, 1], 5, 41, 9⟩,
  ⟨[2, 2], 4, 22, 6⟩,
  ⟨[2, 2, 1, 1, 1, 1], 8, 134, 18⟩,
  ⟨[2, 2, 2, 2, 1], 7, 127, 20⟩,
  ⟨(List.replicate 6 1), 8, 57, 7⟩,
  ⟨[6], 6, 28, 7⟩,
  ⟨[3, 1], 4, 23, 7⟩,
  ⟨[2, 1, 1], 5, 33, 7⟩,
  ⟨[4, 3], 4, 34, 14⟩,
  ⟨[5, 3, 1], 5, 83, 30⟩,
  ⟨[5, 1, 1, 1], 6, 87, 21⟩,
  ⟨[4, 4], 4, 35, 15⟩,
  ⟨[5, 1], 5, 36, 11⟩,
  ⟨[10], 10, 66, 11⟩,
  ⟨(List.replicate 10 1), 12, 133, 11⟩,
  ⟨[2, 1, 1, 1, 1], 7, 73, 11⟩,
  ⟨[7, 1, 1], 7, 92, 22⟩,
  ⟨([3] ++ List.replicate 6 1), 9, 178, 22⟩,
  ⟨[7, 5], 7, 116, 33⟩,
  ⟨[6, 3], 6, 74, 22⟩,
  ⟨[6, 4, 2], 6, 163, 55⟩,
  ⟨[7, 3, 1], 7, 164, 44⟩,
  ⟨[5, 2, 1], 5, 71, 24⟩,
  ⟨(List.replicate 5 1), 7, 43, 6⟩,
  ⟨[6, 5, 4, 4, 1, 1], 8, 1568, 360⟩,
  ⟨(List.replicate 5 2 ++ List.replicate 13 1), 20, 1901, 99⟩,
  ⟨[2, 1, 1, 1], 6, 51, 9⟩,
  ⟨([2, 2] ++ List.replicate 13 1), 17, 737, 45⟩,
  ⟨[8], 8, 45, 9⟩,
  ⟨[23, 15], 23, 2480, 264⟩,
  ⟨(List.replicate 5 2 ++ [1, 1, 1, 1]), 11, 461, 45⟩,
  ⟨[7, 7], 7, 120, 36⟩,
  ⟨([5] ++ List.replicate 10 1), 13, 619, 56⟩,
  ⟨([3, 2] ++ List.replicate 7 1), 11, 434, 44⟩,
  ⟨(List.replicate 7 2 ++ [1]), 10, 406, 44⟩,
  ⟨[3, 3, 3, 3, 2], 7, 303, 55⟩,
  ⟨([2, 2] ++ List.replicate 7 1), 11, 281, 27⟩,
  ⟨[4, 3, 3, 2, 2, 2, 1, 1, 1], 11, 2048, 231⟩,
  ⟨[5], 5, 21, 6⟩,
  ⟨([3] ++ List.replicate 5 2 ++ [1, 1, 1]), 11, 852, 88⟩,
  ⟨(List.replicate 7 1), 9, 73, 8⟩,
  ⟨[5, 3, 1, 1, 1, 1], 8, 374, 66⟩,
  ⟨[6, 5], 6, 83, 27⟩,
  ⟨[4, 4, 2, 1, 1], 7, 314, 63⟩,
  ⟨[3, 3, 1, 1], 6, 106, 22⟩,
  ⟨[8, 7], 8, 164, 44⟩,
  ⟨([2, 2] ++ List.replicate 16 1), 20, 1046, 54⟩,
  ⟨[2, 2, 2, 1, 1, 1], 8, 162, 22⟩,
  ⟨[7, 3, 3, 2, 2, 1, 1], 9, 1648, 308⟩,
  ⟨([7, 4, 2] ++ List.replicate 5 1), 10, 1586, 252⟩,
  ⟨[3, 3, 3, 3, 2, 2, 1, 1, 1, 1], 12, 1868, 180⟩,
  ⟨([5, 2] ++ List.replicate 13 1), 17, 1955, 132⟩,
  ⟨(List.replicate 32 2 ++ [1, 1, 1, 1]), 38, 25679, 693⟩,
  ⟨[18, 1, 1], 18, 532, 55⟩,
  ⟨([4, 4, 2, 2, 2, 2] ++ List.replicate 17 1), 25, 15788, 693⟩,
  ⟨[4, 2, 2, 2], 6, 151, 35⟩,
  ⟨([4, 3] ++ List.replicate 7 1), 11, 706, 77⟩,
  ⟨[4, 3, 3, 3, 2, 2], 8, 776, 132⟩,
  ⟨[5, 2, 2], 5, 81, 28⟩,
  ⟨[15], 15, 136, 16⟩,
  ⟨([2, 2, 2, 2] ++ List.replicate 11 1), 17, 1137, 70⟩,
  ⟨(List.replicate 6 2 ++ List.replicate 16 1), 24, 3244, 140⟩,
  ⟨([47, 2] ++ List.replicate 7 1), 47, 18848, 792⟩,
  ⟨[4, 1, 1], 5, 48, 13⟩,
  ⟨[6, 1], 6, 49, 13⟩,
  ⟨[5, 1, 1], 5, 51, 16⟩,
  ⟨[3, 3, 1], 5, 62, 16⟩,
  ⟨[8, 2, 1], 8, 173, 39⟩,
  ⟨(List.replicate 5 2 ++ [1]), 8, 197, 27⟩,
  ⟨[12], 12, 91, 13⟩,
  ⟨([4, 2, 2] ++ List.replicate 9 1), 14, 1371, 112⟩,
  ⟨[4, 4, 4, 4, 2], 7, 563, 120⟩,
  ⟨[7, 4, 3, 2, 2], 7, 758, 240⟩,
  ⟨([5, 5] ++ List.replicate 9 1), 13, 1619, 156⟩,
  ⟨(List.replicate 6 3 ++ [1, 1]), 10, 1172, 140⟩,
  ⟨[11, 5, 2, 2, 2], 11, 1982, 396⟩,
  ⟨([8, 3, 2, 2] ++ List.replicate 7 1), 13, 3928, 440⟩,
  ⟨[10, 8, 3, 2, 1], 10, 2315, 594⟩,
  ⟨[31], 31, 528, 32⟩,
  ⟨[4, 1], 4, 25, 9⟩,
  ⟨[3, 2], 4, 28, 9⟩,
  ⟨[3, 1, 1, 1], 6, 67, 13⟩,
  ⟨[4, 1, 1, 1], 6, 79, 17⟩,
  ⟨[3, 1, 1, 1, 1], 7, 98, 16⟩,
  ⟨([2] ++ List.replicate 5 1), 8, 99, 13⟩,
  ⟨[4, 2, 2], 5, 75, 22⟩,
  ⟨[4, 3, 1], 5, 76, 23⟩,
  ⟨[3, 2, 2, 1], 6, 112, 23⟩,
  ⟨[4, 2, 1, 1], 6, 115, 26⟩,
  ⟨[8, 1], 8, 81, 17⟩,
  ⟨[5, 1, 1, 1, 1], 7, 133, 26⟩,
  ⟨[4, 2, 2, 1], 6, 139, 32⟩,
  ⟨([2] ++ List.replicate 7 1), 10, 163, 17⟩,
  ⟨[5, 4, 1], 5, 89, 34⟩,
  ⟨[2, 2, 2, 2, 1, 1], 8, 183, 25⟩,
  ⟨[4, 4, 3], 5, 103, 34⟩,
  ⟨[7, 1, 1, 1, 1], 7, 148, 36⟩,
  ⟨[4, 3, 3, 1], 6, 188, 46⟩,
  ⟨[11, 1], 11, 144, 23⟩,
  ⟨(List.replicate 12 1), 14, 183, 13⟩,
  ⟨[9, 2, 1], 9, 217, 44⟩,
  ⟨[3, 3, 2, 2, 2], 7, 258, 46⟩,
  ⟨([2] ++ List.replicate 10 1), 13, 289, 23⟩,
  ⟨([3, 3] ++ List.replicate 6 1), 10, 402, 46⟩,
  ⟨[8, 5], 8, 155, 39⟩,
  ⟨[6, 4, 3, 1], 6, 278, 99⟩,
  ⟨[4, 3, 3, 3, 1], 7, 397, 80⟩,
  ⟨[5, 3, 2, 2, 1, 1], 8, 633, 115⟩,
  ⟨([4, 2] ++ List.replicate 8 1), 12, 703, 68⟩,
  ⟨[4, 4, 4, 3], 6, 263, 69⟩,
  ⟨[12, 3], 12, 290, 46⟩,
  ⟨[7, 4, 2, 2], 7, 396, 119⟩,
  ⟨([5, 3] ++ List.replicate 7 1), 11, 881, 102⟩,
  ⟨[16], 16, 153, 17⟩,
  ⟨[5, 5, 4, 2], 6, 336, 108⟩,
  ⟨([2, 2, 2, 2] ++ List.replicate 8 1), 14, 729, 55⟩,
  ⟨([5, 2, 2] ++ List.replicate 7 1), 12, 1159, 119⟩,
  ⟨[15, 1, 1], 15, 376, 46⟩,
  ⟨[4, 4, 4, 3, 2], 7, 551, 117⟩,
  ⟨([3] ++ List.replicate 14 1), 17, 738, 46⟩,
  ⟨([3, 3, 2, 2] ++ List.replicate 7 1), 13, 1328, 115⟩,
  ⟨[13, 5], 13, 440, 69⟩,
  ⟨([12] ++ List.replicate 6 1), 12, 559, 85⟩,
  ⟨[10, 6, 2], 10, 611, 136⟩,
  ⟨[5, 3, 3, 3, 2, 2], 8, 984, 184⟩,
  ⟨[10, 8, 1], 10, 498, 115⟩,
  ⟨[8, 7, 1, 1, 1, 1], 8, 640, 184⟩,
  ⟨[15, 3, 1], 15, 768, 100⟩,
  ⟨[7, 4, 4, 2, 2], 7, 818, 264⟩,
  ⟨[6, 5, 4, 3, 1], 7, 869, 255⟩,
  ⟨[4, 4, 4, 4, 2, 1, 1], 9, 1457, 220⟩,
  ⟨[14, 7], 14, 596, 92⟩,
  ⟨(List.replicate 7 2 ++ List.replicate 7 1), 16, 1396, 92⟩,
  ⟨[11, 6, 2, 1, 1], 11, 1637, 336⟩,
  ⟨([5, 4, 4, 3] ++ List.replicate 5 1), 11, 2976, 368⟩,
  ⟨[22], 22, 276, 23⟩,
  ⟨(List.replicate 22 1), 24, 553, 23⟩,
  ⟨[19, 1, 1, 1], 19, 780, 77⟩,
  ⟨[9, 8, 4, 1], 9, 1061, 306⟩,
  ⟨[6, 6, 5, 3, 2], 7, 1120, 352⟩,
  ⟨[10, 3, 3, 2, 2, 2], 10, 1916, 396⟩,
  ⟨[11, 11, 1], 11, 650, 144⟩,
  ⟨[15, 8], 15, 732, 108⟩,
  ⟨[16, 7], 16, 804, 108⟩,
  ⟨(List.replicate 11 2 ++ [1]), 14, 1184, 90⟩,
  ⟨([7, 3, 3, 2] ++ List.replicate 8 1), 14, 5279, 510⟩,
  ⟨[15, 8, 1], 15, 1328, 200⟩,
  ⟨([12, 2, 2, 2] ++ List.replicate 6 1), 12, 2377, 385⟩,
  ⟨([8, 3] ++ List.replicate 6 2 ++ [1]), 11, 3632, 528⟩,
  ⟨[9, 3, 3, 3, 2, 2, 2, 2, 1], 11, 5843, 936⟩,
  ⟨[13, 5, 5, 3, 2], 13, 5708, 1008⟩,
  ⟨([7, 3, 3] ++ List.replicate 6 2 ++ [1, 1, 1]), 14, 10169, 990⟩,
  ⟨[6, 6, 6, 5, 4, 1, 1], 9, 4619, 935⟩,
  ⟨[7, 4, 4, 4, 3, 3, 3, 1], 10, 7220, 1232⟩,
  ⟨([3, 3, 3, 3, 2, 2, 2] ++ List.replicate 11 1), 20, 8064, 440⟩,
  ⟨([4, 3, 3, 3, 2, 2, 2] ++ List.replicate 11 1), 20, 13436, 756⟩,
  ⟨[7, 7, 7, 7, 3], 7, 1632, 736⟩,
  ⟨(List.replicate 6 3 ++ [2] ++ List.replicate 11 1), 20, 9216, 504⟩,
  ⟨([2, 2] ++ List.replicate 28 1), 32, 2822, 90⟩,
  ⟨([4, 2, 2] ++ List.replicate 25 1), 30, 7675, 272⟩,
  ⟨(List.replicate 17 2 ++ List.replicate 7 1), 26, 7451, 297⟩,
  ⟨([2, 2] ++ List.replicate 43 1), 47, 6257, 135⟩,
  ⟨(List.replicate 19 2 ++ List.replicate 17 1), 38, 20388, 550⟩,
  ⟨(List.replicate 5 2 ++ List.replicate 46 1), 53, 15497, 297⟩,
  ⟨(List.replicate 14 2 ++ List.replicate 28 1), 44, 23264, 540⟩,
  ⟨(List.replicate 14 2 ++ List.replicate 32 1), 48, 28248, 600⟩,
  ⟨[56, 15], 56, 20168, 792⟩,
  ⟨[117, 1, 1], 117, 20827, 352⟩]

private def tripleFactor (m r : ℕ) : ℕ :=
  match m with
  | 60 => 3
  | 180 => 2
  | 360 => 11
  | 3960 => 7
  | _ => match m, r with
    | 27720, 2699 | 27720, 3107 | 27720, 3818 | 27720, 4619 | 27720, 10448 => 2
    | 27720, 15707 | 27720, 17219 | 27720, 17678 | 27720, 17819 | 27720, 18308 => 2
    | 27720, 19739 | 27720, 22637 | 27720, 25238 | 27720, 25568 | 27720, 27128 => 2
    | 27720, 2468 | 27720, 4448 | 27720, 4904 | 27720, 4988 | 27720, 6528 => 3
    | 27720, 6752 | 27720, 7067 | 27720, 10748 | 27720, 10784 | 27720, 13268 => 3
    | 27720, 13688 | 27720, 13808 | 27720, 16328 | 27720, 19352 | 27720, 19667 => 3
    | 27720, 22628 | 27720, 23384 | 27720, 23699 | 27720, 27668 => 3
    | 27720, 25008 => 5
    | 27720, 8579 | 27720, 21179 => 13
    | 55440, 2699 | 55440, 10448 | 55440, 25568 => 2
    | 55440, 17819 => 17
    | 110880, 25568 => 23
    | _, _ => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem triple_coverage_check :
    (List.range 60).all (fun r => checkCover tripleCertificate 3 tripleFactor 8 60 r) = true := by
  decide +kernel

private theorem triple_coverage (n : ℕ) :
    3 ≤ (tripleCertificate.filter (·.matches n)).length := by
  apply checkCover_sound tripleCertificate 3 tripleFactor n 8 60 (by decide)
  exact List.all_eq_true.mp triple_coverage_check _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem triple_valid_check :
    (seed :: tripleCertificate).all (fun f => decide (f.Valid 28248)) = true := by
  decide +kernel

private theorem triple_valid {f : Family} (hf : f ∈ seed :: tripleCertificate) : f.Valid 28248 :=
  of_decide_eq_true (List.all_eq_true.mp triple_valid_check f hf)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem triple_distinct :
    ((seed :: tripleCertificate).map (fun f => (fromRows f.rows).cells)).Nodup := by
  decide +kernel

/-- Every `n ≥ 28248` is the subdiagram count of at least eight different Young diagrams. -/
theorem eight_le_subdiagramCount_fiber {n : ℕ} (hn : 28248 ≤ n) :
    8 ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  have hcard := count_le_subdiagramCount_fiber hn (fun _ => triple_valid) triple_distinct
  have hcov := triple_coverage n
  omega

private def tailWidth (μ : YoungDiagram) : ℕ := max (μ.rowLen 0) (μ.colLen 0 + 2)

private theorem tailWidth_le (μ : YoungDiagram) : μ.rowLen 0 ≤ tailWidth μ := le_max_left _ _

/-- The subdiagram count at the starting width of the progression for `μ`. -/
noncomputable def tailBase (μ : YoungDiagram) : ℕ :=
  subdiagramCount (prependRow (tailWidth μ) μ (tailWidth_le μ))

/-- The residue class attainable by increasing the first row of a diagram with tail `μ`. -/
def tailMatches (μ : YoungDiagram) (n : ℕ) : Prop :=
  tailBase μ ≡ n [MOD subdiagramCount μ]

private noncomputable def extendTail (n : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  prependRow (tailWidth μ + (n - tailBase μ) / subdiagramCount μ) μ
    ((tailWidth_le μ).trans (Nat.le_add_right _ _))

private theorem extendTail_count {n : ℕ} {μ : YoungDiagram} (hb : tailBase μ ≤ n)
    (hm : tailMatches μ n) : subdiagramCount (extendTail n μ) = n := by
  have hd := (Nat.modEq_iff_dvd' hb).mp hm
  rw [extendTail, subdiagramCount_prependRow_add _ (tailWidth_le μ), ← tailBase,
    Nat.div_mul_cancel hd, Nat.add_sub_of_le hb]

private theorem extendTail_wide (n : ℕ) (μ : YoungDiagram) :
    (extendTail n μ).colLen 0 < (extendTail n μ).rowLen 0 := by
  have hh : (extendTail n μ).colLen 0 ≤ μ.colLen 0 + 1 := by
    apply Nat.le_of_not_gt
    intro h
    have hc : (μ.colLen 0 + 1, 0) ∈ extendTail n μ := YoungDiagram.mem_iff_lt_colLen.mpr h
    change (μ.colLen 0 + 1, 0) ∈ prependRow _ μ _ at hc
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (mem_prependRow_succ.mp hc))
  rw [extendTail, rowLen_prependRow]
  exact hh.trans_lt ((Nat.lt_succ_self _).trans_le
    ((le_max_right (μ.rowLen 0) (μ.colLen 0 + 2)).trans (Nat.le_add_right _ _)))

/-- A fixed finite set of tails gives a lower bound in every residue class above its threshold. -/
theorem twice_ncard_matching_tails_le (tails : Finset YoungDiagram) {n : ℕ}
    (hn : tails.sup tailBase ≤ n) :
    2 * Set.ncard {μ | μ ∈ tails ∧ tailMatches μ n} ≤
      Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  let choices : Set YoungDiagram := {μ | μ ∈ tails ∧ tailMatches μ n}
  let wide (μ : choices) := extendTail n μ.val
  rw [← Nat.card_coe_set_eq]
  apply twice_card_le_subdiagramCount_fiber wide
  · intro μ
    exact extendTail_count ((Finset.le_sup (f := tailBase) μ.2.1).trans hn) μ.2.2
  · intro μ
    exact extendTail_wide n μ.val
  · intro μ ν h
    apply Subtype.ext
    simpa only [wide, extendTail, dropFirstRow_prependRow] using congrArg dropFirstRow h

/-- Residue covers with arbitrarily large multiplicity imply the OEIS A116473 conjecture. -/
theorem tendsto_of_tail_covers
    (hc : ∀ k : ℕ, ∃ tails : Finset YoungDiagram,
      ∀ n : ℕ, k ≤ Set.ncard {μ | μ ∈ tails ∧ tailMatches μ n}) :
    Filter.Tendsto (fun n : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = n})
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro k
  obtain ⟨tails, ht⟩ := hc k
  refine ⟨tails.sup tailBase, fun n hn => ?_⟩
  have hl := twice_ncard_matching_tails_le tails hn
  have h := ht n
  omega

section ResidueProfiles

open Filter

/-- Compatible choices of residues modulo every positive integer. -/
structure ResidueProfile where
  value : ℕ → ℕ
  value_lt (m : ℕ) (hm : 0 < m) : value m < m
  compatible {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (h : d ∣ m) : value m % d = value d

/-- The profile obtained by taking the residues of a single integer. -/
def integerResidueProfile (z : ℤ) : ResidueProfile where
  value m := (z % (m : ℤ)).toNat
  value_lt m hm := by
    have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne')]
    exact Int.emod_lt_of_pos _ hm'
  compatible {m d} hm hd h := by
    have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
    have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne'), Int.emod_emod_of_dvd]
    exact Int.natCast_dvd_natCast.mpr h

/-- A tail matches the residue chosen at its progression's modulus. -/
def profileMatches (r : ResidueProfile) (μ : YoungDiagram) : Prop :=
  tailBase μ % subdiagramCount μ = r.value (subdiagramCount μ)

private theorem count_pos (μ : YoungDiagram) : 0 < subdiagramCount μ :=
  (Nat.zero_lt_succ _).trans_le (rowLen_succ_le_subdiagramCount μ)

theorem profileMatches_integer_iff (z : ℤ) (μ : YoungDiagram) :
    profileMatches (integerResidueProfile z) μ ↔ ((tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)]) := by
  have hm : 0 < (subdiagramCount μ : ℤ) := by exact_mod_cast count_pos μ
  unfold profileMatches integerResidueProfile Int.ModEq
  rw [← Int.ofNat_inj, Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')]

private theorem exists_profile_eventually (U : Ultrafilter ℕ) :
    ∃ r : ResidueProfile, ∀ m, 0 < m → ∀ᶠ n in (U : Filter ℕ), n % m = r.value m := by
  have hm₀ (m : ℕ) : ∃ c : ℕ, 0 < m → ∀ᶠ n in (U : Filter ℕ), n % m = c := by
    by_cases hm : 0 < m
    · have hh : ∀ᶠ n in (U : Filter ℕ), ∃ c ∈ {i | i < m}, n % m = c :=
        Eventually.of_forall fun n => ⟨n % m, Nat.mod_lt _ hm, rfl⟩
      obtain ⟨c, _, hc⟩ :=
        (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_lt_nat m)).mp hh
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => False.elim (hm h)⟩
  choose r hr using hm₀
  have hsmall (m : ℕ) (hm : 0 < m) : r m < m := by
    obtain ⟨n, hn⟩ := (hr m hm).exists
    rw [← hn]
    exact Nat.mod_lt _ hm
  have hcompat {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (h : d ∣ m) : r m % d = r d := by
    obtain ⟨n, hn, hn'⟩ := ((hr m hm).and (hr d hd)).exists
    rw [← hn, Nat.mod_mod_of_dvd _ h, hn']
  exact ⟨⟨r, hsmall, hcompat⟩, hr⟩

private theorem profile_on_finset (r : ResidueProfile) (T : Finset YoungDiagram) :
    ∃ n : ℕ, ∀ μ ∈ T, tailMatches μ n ↔ profileMatches r μ := by
  let M := ∏ μ ∈ T, subdiagramCount μ
  have hM : 0 < M := Nat.pos_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun μ _ => (count_pos μ).ne')
  refine ⟨r.value M, fun μ hμ => ?_⟩
  have hd : subdiagramCount μ ∣ M := Finset.dvd_prod_of_mem subdiagramCount hμ
  have hc := r.compatible hM (count_pos μ) hd
  unfold tailMatches Nat.ModEq profileMatches
  rw [hc]

/-- For a given multiplicity, a uniform finite cover exists exactly when each compatible residue
profile has that many matching tails. -/
theorem finite_tail_covers_iff_profiles (k : ℕ) :
    (∃ T : Finset YoungDiagram, ∀ n : ℕ, k ≤ Set.ncard {μ | μ ∈ T ∧ tailMatches μ n}) ↔
    ∀ r : ResidueProfile, ∃ T : Finset YoungDiagram, k ≤ Set.ncard {μ | μ ∈ T ∧ profileMatches r μ} := by
  classical
  constructor
  · rintro ⟨T, ht⟩ r
    obtain ⟨n, hn⟩ := profile_on_finset r T
    have he : {μ | μ ∈ T ∧ tailMatches μ n} = {μ | μ ∈ T ∧ profileMatches r μ} := by
      ext μ
      exact and_congr_right (hn μ)
    exact ⟨T, he ▸ ht n⟩
  · intro hp
    by_contra! h
    let avoid (T : Finset YoungDiagram) : Set ℕ :=
      {n | Set.ncard {μ | μ ∈ T ∧ tailMatches μ n} < k}
    let f (T : Finset YoungDiagram) : Filter ℕ := Filter.principal (avoid T)
    have hm {T T' : Finset YoungDiagram} (hsub : T ⊆ T') : f T' ≤ f T := by
      apply Filter.principal_mono.mpr
      intro n hn
      have hs : {μ | μ ∈ T ∧ tailMatches μ n} ⊆ {μ | μ ∈ T' ∧ tailMatches μ n} :=
        fun μ hμ => ⟨hsub hμ.1, hμ.2⟩
      exact (Set.ncard_le_ncard hs (T'.finite_toSet.subset fun _ hx => hx.1)).trans_lt hn
    have hdir : Directed (· ≥ ·) f := fun A B =>
      ⟨A ∪ B, hm Finset.subset_union_left, hm Finset.subset_union_right⟩
    have : NeBot (⨅ T, f T) := Filter.iInf_neBot_of_directed' hdir
      (fun T => Filter.principal_neBot_iff.mpr (h T))
    obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (⨅ T, f T)
    obtain ⟨r, hr⟩ := exists_profile_eventually U
    obtain ⟨T, hT⟩ := hp r
    have hu : ∀ᶠ n in (U : Filter ℕ), ∀ μ ∈ T, n % subdiagramCount μ = r.value (subdiagramCount μ) :=
      (Filter.eventually_all_finset T).mpr fun μ _ => hr _ (count_pos μ)
    have ha : ∀ᶠ n in (U : Filter ℕ), n ∈ avoid T :=
      Filter.le_principal_iff.mp (hU.trans (iInf_le f T))
    obtain ⟨n, hn, hmod⟩ := (ha.and hu).exists
    have he : {μ | μ ∈ T ∧ tailMatches μ n} = {μ | μ ∈ T ∧ profileMatches r μ} := by
      ext μ
      apply and_congr_right
      intro hμ
      unfold tailMatches Nat.ModEq profileMatches
      rw [hmod μ hμ]
    exact (Nat.not_lt_of_ge (he.symm ▸ hT)) hn

/-- Arbitrary finite multiplicity is equivalent to infinitude of the matches of every profile. -/
theorem all_tail_covers_iff_infinite_profile_matches :
    (∀ k : ℕ, ∃ T : Finset YoungDiagram, ∀ n : ℕ, k ≤ Set.ncard {μ | μ ∈ T ∧ tailMatches μ n}) ↔
    ∀ r : ResidueProfile, {μ | profileMatches r μ}.Infinite := by
  constructor
  · intro hc r
    by_contra! hf
    let s : Set YoungDiagram := {μ | profileMatches r μ}
    obtain ⟨T, ht⟩ := (finite_tail_covers_iff_profiles (s.ncard + 1)).mp (hc (s.ncard + 1)) r
    have hs : Set.ncard {μ | μ ∈ T ∧ profileMatches r μ} ≤ s.ncard :=
      Set.ncard_le_ncard (fun _ h => h.2) hf
    exact (Nat.not_succ_le_self _) (ht.trans hs)
  · intro hc k
    apply (finite_tail_covers_iff_profiles k).mpr
    intro r
    obtain ⟨T, hT, hcard⟩ := (hc r).exists_subset_card_eq k
    refine ⟨T, ?_⟩
    have he : {μ | μ ∈ T ∧ profileMatches r μ} = (T : Set YoungDiagram) := by
      ext μ
      exact ⟨And.left, fun hm => ⟨hm, hT hm⟩⟩
    rw [he, Set.ncard_coe_finset, hcard]

/-- The conjecture follows if every compatible residue profile matches infinitely many tails. -/
theorem tendsto_of_infinite_profile_matches (hc : ∀ r : ResidueProfile, {μ | profileMatches r μ}.Infinite) :
    Filter.Tendsto (fun n : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = n})
      Filter.atTop Filter.atTop :=
  tendsto_of_tail_covers (all_tail_covers_iff_infinite_profile_matches.mpr hc)

private theorem tendsto_fiber_of_eventual_tail_matches {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    {s : Set YoungDiagram} (hinf : s.Infinite) (hg : Tendsto f l atTop)
    (hm : ∀ μ ∈ s, ∀ᶠ i in l, tailMatches μ (f i)) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  apply tendsto_atTop.mpr
  intro k
  obtain ⟨T, hT, hsize⟩ := hinf.exists_subset_card_eq k
  have hb : ∀ᶠ i in l, T.sup tailBase ≤ f i := (tendsto_atTop.mp hg) _
  have ht : ∀ᶠ i in l, ∀ μ ∈ T, tailMatches μ (f i) :=
    (Filter.eventually_all_finset T).mpr fun μ hμ => hm μ (hT hμ)
  filter_upwards [hb, ht] with i hi hmod
  have hs : {μ | μ ∈ T ∧ tailMatches μ (f i)} = (T : Set YoungDiagram) := by
    ext μ
    exact ⟨And.left, fun hμ => ⟨hμ, hmod μ hμ⟩⟩
  have h := twice_ncard_matching_tails_le T hi
  rw [hs, Set.ncard_coe_finset, hsize] at h
  omega

/-- A growing sequence converging to an infinitely matched profile has growing fibers. -/
theorem tendsto_fiber_along_profile {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (r : ResidueProfile) (hmatch : {μ | profileMatches r μ}.Infinite)
    (hg : Tendsto f l atTop)
    (hr : ∀ m : ℕ, 0 < m → ∀ᶠ i in l, f i % m = r.value m) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  apply tendsto_fiber_of_eventual_tail_matches hmatch hg
  intro μ hμ
  exact (hr _ (count_pos μ)).mono fun _ h => hμ.trans h.symm

end ResidueProfiles

private def CanonicalRows : List ℕ → Prop
  | [] => True
  | w :: rows => 0 < w ∧ rows.headD 0 ≤ w ∧ CanonicalRows rows

private instance (rows : List ℕ) : Decidable (CanonicalRows rows) := by
  induction rows <;> unfold CanonicalRows <;> infer_instance

private theorem dropFirstRow_fromRows_cons {w : ℕ} {rows : List ℕ} (h : rows.headD 0 ≤ w) :
    dropFirstRow (fromRows (w :: rows)) = fromRows rows := by
  change dropFirstRow (prependRow w (capWidth w (fromRows rows)) _) = _
  rw [dropFirstRow_prependRow, capWidth_eq_self ((rowLen_fromRows _).le.trans h)]

private theorem canonicalRows_injective {a b : List ℕ} (ha : CanonicalRows a)
    (hb : CanonicalRows b) (h : fromRows a = fromRows b) : a = b := by
  have hw := congrArg (fun μ : YoungDiagram => μ.rowLen 0) h
  simp only [rowLen_fromRows] at hw
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons w rows =>
      change 0 = w at hw
      exact False.elim ((Nat.ne_of_gt hb.1) hw.symm)
  | cons w rows ih =>
    cases b with
    | nil =>
      change w = 0 at hw
      exact False.elim ((Nat.ne_of_gt ha.1) hw)
    | cons v rest =>
      change w = v at hw
      have ht := congrArg dropFirstRow h
      rw [dropFirstRow_fromRows_cons ha.2.1, dropFirstRow_fromRows_cons hb.2.1] at ht
      have hh := congrArg (fun μ : YoungDiagram => μ.rowLen 0) ht
      simp only [rowLen_fromRows] at hh
      exact congrArg₂ List.cons hw (ih ha.2.2 hb.2.2 ht hh)

private theorem distinct_of_canonical {families : List Family}
    (hc : ∀ f ∈ families, CanonicalRows f.rows) (hd : (families.map Family.rows).Nodup) :
    (families.map (fun f => (fromRows f.rows).cells)).Nodup := by
  apply (hd.of_map Family.rows).map_on
  intro f hf g hg h
  apply List.inj_on_of_nodup_map hd hf hg
  exact canonicalRows_injective (hc _ hf) (hc _ hg) (YoungDiagram.ext h)

/-! A fourfold cover obtained by further splitting the exceptional residue classes. -/

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private def quadCertificate : List Family := [
  ⟨[1], 3, 7, 2⟩,
  ⟨[2], 3, 9, 3⟩,
  ⟨[3], 3, 10, 4⟩,
  ⟨[1, 1], 4, 13, 3⟩,
  ⟨[4], 4, 15, 5⟩,
  ⟨[2, 1], 4, 19, 5⟩,
  ⟨[1, 1, 1], 5, 21, 4⟩,
  ⟨[5], 5, 21, 6⟩,
  ⟨[2, 2], 4, 22, 6⟩,
  ⟨[3, 1], 4, 23, 7⟩,
  ⟨[4, 1], 4, 25, 9⟩,
  ⟨[3, 2], 4, 28, 9⟩,
  ⟨[6], 6, 28, 7⟩,
  ⟨[3, 3], 4, 30, 10⟩,
  ⟨[1, 1, 1, 1], 6, 31, 5⟩,
  ⟨[4, 2], 4, 31, 12⟩,
  ⟨[2, 1, 1], 5, 33, 7⟩,
  ⟨[4, 3], 4, 34, 14⟩,
  ⟨[4, 4], 4, 35, 15⟩,
  ⟨[5, 1], 5, 36, 11⟩,
  ⟨[7], 7, 36, 8⟩,
  ⟨[2, 2, 1], 5, 41, 9⟩,
  ⟨[3, 1, 1], 5, 42, 10⟩,
  ⟨(List.replicate 5 1), 7, 43, 6⟩,
  ⟨[2, 2, 2], 5, 45, 10⟩,
  ⟨[8], 8, 45, 9⟩,
  ⟨[4, 1, 1], 5, 48, 13⟩,
  ⟨[6, 1], 6, 49, 13⟩,
  ⟨[2, 1, 1, 1], 6, 51, 9⟩,
  ⟨[5, 1, 1], 5, 51, 16⟩,
  ⟨[5, 3], 5, 52, 18⟩,
  ⟨[3, 2, 1], 5, 56, 14⟩,
  ⟨[5, 5], 5, 56, 21⟩,
  ⟨(List.replicate 6 1), 8, 57, 7⟩,
  ⟨[3, 3, 1], 5, 62, 16⟩,
  ⟨[3, 2, 2], 5, 63, 16⟩,
  ⟨[6, 2], 6, 64, 18⟩,
  ⟨[2, 2, 1, 1], 6, 66, 12⟩,
  ⟨[4, 2, 1], 5, 66, 19⟩,
  ⟨[10], 10, 66, 11⟩,
  ⟨[3, 1, 1, 1], 6, 67, 13⟩,
  ⟨[6, 1, 1], 6, 70, 19⟩,
  ⟨[5, 2, 1], 5, 71, 24⟩,
  ⟨[3, 3, 2], 5, 72, 19⟩,
  ⟨[2, 1, 1, 1, 1], 7, 73, 11⟩,
  ⟨(List.replicate 7 1), 9, 73, 8⟩,
  ⟨[6, 3], 6, 74, 22⟩,
  ⟨[4, 2, 2], 5, 75, 22⟩,
  ⟨[2, 2, 2, 1], 6, 76, 14⟩,
  ⟨[4, 3, 1], 5, 76, 23⟩,
  ⟨[4, 1, 1, 1], 6, 79, 17⟩,
  ⟨[8, 1], 8, 81, 17⟩,
  ⟨[5, 2, 2], 5, 81, 28⟩,
  ⟨[5, 3, 1], 5, 83, 30⟩,
  ⟨[6, 5], 6, 83, 27⟩,
  ⟨[5, 1, 1, 1], 6, 87, 21⟩,
  ⟨[5, 4, 1], 5, 89, 34⟩,
  ⟨[12], 12, 91, 13⟩,
  ⟨[7, 1, 1], 7, 92, 22⟩,
  ⟨[3, 2, 1, 1], 6, 94, 19⟩,
  ⟨[3, 1, 1, 1, 1], 7, 98, 16⟩,
  ⟨([2] ++ List.replicate 5 1), 8, 99, 13⟩,
  ⟨[9, 1], 9, 100, 19⟩,
  ⟨[7, 3], 7, 100, 26⟩,
  ⟨[3, 3, 1, 1], 6, 106, 22⟩,
  ⟨(List.replicate 9 1), 11, 111, 10⟩,
  ⟨[3, 2, 2, 1], 6, 112, 23⟩,
  ⟨[4, 2, 1, 1], 6, 115, 26⟩,
  ⟨[7, 5], 7, 116, 33⟩,
  ⟨[7, 7], 7, 120, 36⟩,
  ⟨[2, 2, 2, 2, 1], 7, 127, 20⟩,
  ⟨([2] ++ List.replicate 6 1), 9, 129, 15⟩,
  ⟨[5, 1, 1, 1, 1], 7, 133, 26⟩,
  ⟨(List.replicate 10 1), 12, 133, 11⟩,
  ⟨[2, 2, 1, 1, 1, 1], 8, 134, 18⟩,
  ⟨[7, 2, 1], 7, 134, 34⟩,
  ⟨([3] ++ List.replicate 5 1), 8, 135, 19⟩,
  ⟨[6, 2, 1, 1], 6, 136, 40⟩,
  ⟨[15], 15, 136, 16⟩,
  ⟨[4, 2, 2, 1], 6, 139, 32⟩,
  ⟨[11, 1], 11, 144, 23⟩,
  ⟨[9, 1, 1], 9, 145, 28⟩,
  ⟨[7, 1, 1, 1, 1], 7, 148, 36⟩,
  ⟨[4, 2, 2, 2], 6, 151, 35⟩,
  ⟨[16], 16, 153, 17⟩,
  ⟨[8, 5], 8, 155, 39⟩,
  ⟨[5, 3, 1, 1], 6, 156, 42⟩,
  ⟨[2, 2, 2, 1, 1, 1], 8, 162, 22⟩,
  ⟨[3, 3, 1, 1, 1], 7, 162, 28⟩,
  ⟨([2] ++ List.replicate 7 1), 10, 163, 17⟩,
  ⟨[6, 4, 2], 6, 163, 55⟩,
  ⟨[7, 3, 1], 7, 164, 44⟩,
  ⟨[8, 7], 8, 164, 44⟩,
  ⟨[12, 1], 12, 169, 25⟩,
  ⟨[8, 2, 1], 8, 173, 39⟩,
  ⟨[5, 5, 1, 1], 6, 177, 51⟩,
  ⟨([3] ++ List.replicate 6 1), 9, 178, 22⟩,
  ⟨[2, 2, 2, 2, 1, 1], 8, 183, 25⟩,
  ⟨(List.replicate 12 1), 14, 183, 13⟩,
  ⟨[7, 4, 1], 7, 184, 52⟩,
  ⟨[4, 3, 3, 1], 6, 188, 46⟩,
  ⟨[18], 18, 190, 19⟩,
  ⟨(List.replicate 5 2 ++ [1]), 8, 197, 27⟩,
  ⟨([2] ++ List.replicate 8 1), 11, 201, 19⟩,
  ⟨[10, 3], 10, 202, 38⟩,
  ⟨(List.replicate 6 2), 8, 204, 28⟩,
  ⟨[11, 1, 1], 11, 210, 34⟩,
  ⟨(List.replicate 13 1), 15, 211, 14⟩,
  ⟨[9, 7], 9, 216, 52⟩,
  ⟨[2, 2, 2, 1, 1, 1, 1], 9, 217, 26⟩,
  ⟨[9, 2, 1], 9, 217, 44⟩,
  ⟨[5, 4, 2, 1], 6, 227, 66⟩,
  ⟨[3, 3, 1, 1, 1, 1], 8, 230, 34⟩,
  ⟨([2] ++ List.replicate 9 1), 12, 243, 21⟩,
  ⟨[7, 5, 2], 7, 248, 76⟩,
  ⟨[21], 21, 253, 22⟩,
  ⟨([5] ++ List.replicate 6 1), 9, 255, 36⟩,
  ⟨[5, 4, 3, 1], 6, 255, 76⟩,
  ⟨[3, 3, 2, 2, 2], 7, 258, 46⟩,
  ⟨[4, 4, 4, 3], 6, 263, 69⟩,
  ⟨[6, 3, 3, 2], 6, 271, 91⟩,
  ⟨(List.replicate 5 2 ++ [1, 1]), 9, 273, 33⟩,
  ⟨[22], 22, 276, 23⟩,
  ⟨[6, 4, 3, 1], 6, 278, 99⟩,
  ⟨[7, 5, 3], 7, 279, 88⟩,
  ⟨([2, 2] ++ List.replicate 7 1), 11, 281, 27⟩,
  ⟨[13, 1, 1], 13, 287, 40⟩,
  ⟨[7, 7, 1, 1], 7, 288, 92⟩,
  ⟨([2] ++ List.replicate 10 1), 13, 289, 23⟩,
  ⟨(List.replicate 6 2 ++ [1]), 9, 289, 35⟩,
  ⟨[12, 3], 12, 290, 46⟩,
  ⟨[7, 3, 1, 1, 1], 7, 292, 80⟩,
  ⟨[3, 3, 3, 3, 2], 7, 303, 55⟩,
  ⟨([7] ++ List.replicate 6 1), 9, 304, 50⟩,
  ⟨(List.replicate 16 1), 18, 307, 17⟩,
  ⟨[11, 5], 11, 308, 57⟩,
  ⟨[4, 4, 2, 1, 1], 7, 314, 63⟩,
  ⟨[11, 2, 1], 11, 320, 54⟩,
  ⟨[6, 6, 4, 1], 6, 326, 132⟩,
  ⟨[4, 2, 2, 1, 1, 1], 8, 327, 52⟩,
  ⟨[7, 4, 1, 1, 1], 7, 332, 96⟩,
  ⟨[5, 5, 4, 2], 6, 336, 108⟩,
  ⟨[10, 3, 1], 10, 338, 65⟩,
  ⟨([2] ++ List.replicate 11 1), 14, 339, 25⟩,
  ⟨([2, 2] ++ List.replicate 8 1), 12, 342, 30⟩,
  ⟨[3, 2, 2, 1, 1, 1, 1], 9, 343, 44⟩,
  ⟨[11, 7], 11, 344, 68⟩,
  ⟨[25], 25, 351, 26⟩,
  ⟨[4, 4, 3, 1, 1], 7, 353, 72⟩,
  ⟨[7, 5, 1, 1, 1], 7, 356, 108⟩,
  ⟨[3, 3, 2, 2, 1, 1], 8, 363, 55⟩,
  ⟨[9, 6, 1], 9, 365, 88⟩,
  ⟨[5, 3, 1, 1, 1, 1], 8, 374, 66⟩,
  ⟨[15, 1, 1], 15, 376, 46⟩,
  ⟨(List.replicate 18 1), 20, 381, 19⟩,
  ⟨[7, 4, 2, 2], 7, 396, 119⟩,
  ⟨([3, 3] ++ List.replicate 6 1), 10, 402, 46⟩,
  ⟨(List.replicate 7 2 ++ [1]), 10, 406, 44⟩,
  ⟨([3] ++ List.replicate 10 1), 13, 410, 34⟩,
  ⟨[12, 7], 12, 420, 76⟩,
  ⟨[3, 3, 3, 3, 1, 1], 8, 423, 65⟩,
  ⟨([2, 2, 2] ++ List.replicate 7 1), 12, 430, 38⟩,
  ⟨([3, 2] ++ List.replicate 7 1), 11, 434, 44⟩,
  ⟨[13, 5], 13, 440, 69⟩,
  ⟨(List.replicate 5 2 ++ [1, 1, 1, 1]), 11, 461, 45⟩,
  ⟨[8, 3, 1, 1, 1, 1], 8, 470, 114⟩,
  ⟨([6] ++ List.replicate 8 1), 11, 471, 55⟩,
  ⟨[4, 4, 3, 2, 2], 7, 476, 99⟩,
  ⟨([2, 2] ++ List.replicate 10 1), 14, 482, 36⟩,
  ⟨[11, 4, 1], 11, 482, 88⟩,
  ⟨[5, 3, 3, 3, 1], 7, 487, 110⟩,
  ⟨[10, 8, 1], 10, 498, 115⟩,
  ⟨(List.replicate 21 1), 23, 507, 22⟩,
  ⟨[4, 3, 2, 2, 1, 1], 8, 513, 85⟩,
  ⟨[4, 4, 3, 3, 2], 7, 515, 108⟩,
  ⟨[31], 31, 528, 32⟩,
  ⟨(List.replicate 7 2 ++ [1, 1]), 11, 531, 52⟩,
  ⟨[18, 1, 1], 18, 532, 55⟩,
  ⟨(List.replicate 8 2 ++ [1]), 11, 551, 54⟩,
  ⟨[4, 4, 4, 3, 2], 7, 551, 117⟩,
  ⟨(List.replicate 22 1), 24, 553, 23⟩,
  ⟨([4, 3] ++ List.replicate 6 1), 10, 556, 68⟩,
  ⟨([12] ++ List.replicate 6 1), 12, 559, 85⟩,
  ⟨([3] ++ List.replicate 12 1), 15, 562, 40⟩,
  ⟨[6, 5, 3, 1, 1], 7, 563, 156⟩,
  ⟨[4, 4, 4, 4, 2], 7, 563, 120⟩,
  ⟨[14, 7], 14, 596, 92⟩,
  ⟨[7, 3, 3, 2, 2], 7, 598, 176⟩,
  ⟨[3, 3, 3, 3, 1, 1, 1], 9, 599, 80⟩,
  ⟨[10, 6, 2], 10, 611, 136⟩,
  ⟨([2, 2, 2, 2] ++ List.replicate 7 1), 13, 613, 50⟩,
  ⟨[15, 1, 1, 1, 1], 15, 616, 76⟩,
  ⟨([5] ++ List.replicate 10 1), 13, 619, 56⟩,
  ⟨(List.replicate 6 2 ++ [1, 1, 1, 1]), 12, 628, 56⟩,
  ⟨[8, 7, 1, 1, 1, 1], 8, 640, 184⟩,
  ⟨([2] ++ List.replicate 16 1), 19, 649, 35⟩,
  ⟨[11, 11, 1], 11, 650, 144⟩,
  ⟨[7, 5, 2, 2, 2], 7, 668, 216⟩,
  ⟨[11, 2, 1, 1, 1, 1], 11, 683, 117⟩,
  ⟨([5, 3] ++ List.replicate 6 1), 10, 688, 90⟩,
  ⟨[15, 2, 2], 15, 691, 88⟩,
  ⟨([4, 2] ++ List.replicate 8 1), 12, 703, 68⟩,
  ⟨(List.replicate 25 1), 27, 703, 26⟩,
  ⟨([4, 3] ++ List.replicate 7 1), 11, 706, 77⟩,
  ⟨[8, 5, 2, 1, 1], 8, 707, 195⟩,
  ⟨([2, 2, 2, 2] ++ List.replicate 8 1), 14, 729, 55⟩,
  ⟨[15, 8], 15, 732, 108⟩,
  ⟨([2, 2] ++ List.replicate 13 1), 17, 737, 45⟩,
  ⟨([3] ++ List.replicate 14 1), 17, 738, 46⟩,
  ⟨[8, 6, 2, 1, 1], 8, 749, 216⟩,
  ⟨[7, 4, 3, 2, 2], 7, 758, 240⟩,
  ⟨[15, 3, 1], 15, 768, 100⟩,
  ⟨[4, 3, 3, 3, 2, 2], 8, 776, 132⟩,
  ⟨([5, 4] ++ List.replicate 6 1), 10, 779, 104⟩,
  ⟨[19, 1, 1, 1], 19, 780, 77⟩,
  ⟨[27, 1], 27, 784, 55⟩,
  ⟨[16, 7], 16, 804, 108⟩,
  ⟨[7, 6, 3, 2, 1], 7, 813, 286⟩,
  ⟨[7, 4, 4, 2, 2], 7, 818, 264⟩,
  ⟨[6, 2, 2, 2, 2, 1, 1], 9, 823, 133⟩,
  ⟨[5, 5, 5, 3, 2], 7, 848, 216⟩,
  ⟨([3] ++ List.replicate 5 2 ++ [1, 1, 1]), 11, 852, 88⟩,
  ⟨[23, 1, 1], 23, 852, 70⟩,
  ⟨[7, 5, 3, 2, 2], 7, 854, 288⟩,
  ⟨[11, 9, 2], 11, 858, 190⟩,
  ⟨[6, 5, 4, 3, 1], 7, 869, 255⟩,
  ⟨[18, 5], 18, 875, 99⟩,
  ⟨([5, 3] ++ List.replicate 7 1), 11, 881, 102⟩,
  ⟨([7, 7] ++ List.replicate 5 1), 9, 892, 176⟩,
  ⟨[5, 3, 3, 3, 2, 1], 8, 917, 171⟩,
  ⟨[7, 3, 3, 2, 1, 1], 8, 923, 210⟩,
  ⟨[10, 6, 2, 1], 10, 956, 216⟩,
  ⟨[8, 3, 3, 2, 1, 1], 8, 960, 247⟩,
  ⟨[16, 15], 16, 968, 152⟩,
  ⟨[5, 3, 3, 3, 2, 2], 8, 984, 184⟩,
  ⟨[7, 5, 5, 3, 1], 7, 987, 352⟩,
  ⟨([3, 3] ++ List.replicate 11 1), 15, 1042, 76⟩,
  ⟨[6, 5, 4, 4, 2], 7, 1043, 312⟩,
  ⟨([2, 2] ++ List.replicate 16 1), 20, 1046, 54⟩,
  ⟨([3] ++ List.replicate 17 1), 20, 1047, 55⟩,
  ⟨[5, 4, 4, 3, 1, 1], 8, 1071, 209⟩,
  ⟨[32, 1], 32, 1089, 65⟩,
  ⟨([15] ++ List.replicate 8 1), 15, 1096, 136⟩,
  ⟨[6, 6, 5, 3, 2], 7, 1120, 352⟩,
  ⟨([4, 3, 3] ++ List.replicate 6 1), 11, 1133, 126⟩,
  ⟨[17, 15], 17, 1136, 168⟩,
  ⟨([2, 2, 2, 2] ++ List.replicate 11 1), 17, 1137, 70⟩,
  ⟨([5] ++ List.replicate 14 1), 17, 1143, 76⟩,
  ⟨(List.replicate 10 2 ++ [1, 1]), 14, 1158, 88⟩,
  ⟨([5, 2, 2] ++ List.replicate 7 1), 12, 1159, 119⟩,
  ⟨(List.replicate 6 3 ++ [1, 1]), 10, 1172, 140⟩,
  ⟨(List.replicate 11 2 ++ [1]), 14, 1184, 90⟩,
  ⟨([5, 5, 2] ++ List.replicate 5 1), 10, 1241, 171⟩,
  ⟨[7, 3, 3, 3, 2, 2], 8, 1244, 288⟩,
  ⟨([4, 3] ++ List.replicate 10 1), 14, 1264, 104⟩,
  ⟨[10, 3, 3, 3, 1], 10, 1267, 260⟩,
  ⟨[12, 9, 3], 12, 1285, 266⟩,
  ⟨(List.replicate 6 3 ++ [2, 1]), 10, 1286, 154⟩,
  ⟨[18, 15], 18, 1320, 184⟩,
  ⟨[15, 8, 1], 15, 1328, 200⟩,
  ⟨[7, 6, 2, 1, 1, 1, 1], 9, 1349, 270⟩,
  ⟨[23, 2, 1], 23, 1358, 114⟩,
  ⟨([4, 2, 2] ++ List.replicate 9 1), 14, 1371, 112⟩,
  ⟨(List.replicate 7 2 ++ List.replicate 7 1), 16, 1396, 92⟩,
  ⟨[7, 3, 3, 2, 1, 1, 1], 9, 1399, 260⟩,
  ⟨(List.replicate 10 2 ++ [1, 1, 1]), 15, 1401, 99⟩,
  ⟨[8, 5, 3, 2, 1, 1], 8, 1435, 418⟩,
  ⟨[4, 4, 4, 4, 2, 1, 1], 9, 1457, 220⟩,
  ⟨([2, 2, 2, 2] ++ List.replicate 13 1), 19, 1459, 80⟩,
  ⟨([4] ++ List.replicate 18 1), 21, 1504, 77⟩,
  ⟨([2, 2] ++ List.replicate 20 1), 24, 1542, 66⟩,
  ⟨[8, 4, 4, 4, 1, 1], 8, 1548, 440⟩,
  ⟨[6, 5, 4, 4, 1, 1], 8, 1568, 360⟩,
  ⟨([2] ++ List.replicate 26 1), 29, 1569, 55⟩,
  ⟨([7, 4, 2] ++ List.replicate 5 1), 10, 1586, 252⟩,
  ⟨([5, 3] ++ List.replicate 10 1), 14, 1604, 138⟩,
  ⟨([5, 5] ++ List.replicate 9 1), 13, 1619, 156⟩,
  ⟨[7, 7, 7, 7, 3], 7, 1632, 736⟩,
  ⟨([5] ++ List.replicate 17 1), 20, 1641, 91⟩,
  ⟨[7, 3, 3, 2, 2, 1, 1], 9, 1648, 308⟩,
  ⟨[20, 15], 20, 1736, 216⟩,
  ⟨[12, 11, 2, 1], 12, 1750, 374⟩,
  ⟨[6, 6, 5, 2, 2, 1], 8, 1765, 418⟩,
  ⟨[7, 4, 2, 2, 2, 2, 1], 9, 1824, 350⟩,
  ⟨([2, 2] ++ List.replicate 22 1), 26, 1826, 72⟩,
  ⟨([4] ++ List.replicate 5 3 ++ [1, 1]), 10, 1858, 238⟩,
  ⟨[3, 3, 3, 3, 2, 2, 1, 1, 1, 1], 12, 1868, 180⟩,
  ⟨(List.replicate 5 2 ++ List.replicate 13 1), 20, 1901, 99⟩,
  ⟨[10, 3, 3, 2, 2, 2], 10, 1916, 396⟩,
  ⟨([5, 2] ++ List.replicate 13 1), 17, 1955, 132⟩,
  ⟨([8, 5, 2] ++ List.replicate 5 1), 10, 1961, 351⟩,
  ⟨[11, 5, 2, 2, 2], 11, 1982, 396⟩,
  ⟨(List.replicate 11 2 ++ [1, 1, 1, 1]), 17, 2033, 126⟩,
  ⟨[4, 3, 3, 2, 2, 2, 1, 1, 1], 11, 2048, 231⟩,
  ⟨[4, 4, 4, 4, 2, 1, 1, 1], 10, 2054, 270⟩,
  ⟨[63], 63, 2080, 64⟩,
  ⟨([7, 4] ++ List.replicate 9 1), 13, 2144, 228⟩,
  ⟨[12, 7, 2, 1, 1], 12, 2160, 418⟩,
  ⟨[13, 10, 7], 13, 2174, 456⟩,
  ⟨(List.replicate 14 2 ++ [1]), 17, 2177, 135⟩,
  ⟨[11, 6, 2, 2, 2], 11, 2192, 456⟩,
  ⟨([2, 2, 2, 2] ++ List.replicate 17 1), 23, 2223, 100⟩,
  ⟨[10, 3, 3, 3, 3, 2], 10, 2240, 468⟩,
  ⟨([11, 4, 2] ++ List.replicate 5 1), 11, 2308, 440⟩,
  ⟨[10, 8, 3, 2, 1], 10, 2315, 594⟩,
  ⟨([9] ++ List.replicate 16 1), 19, 2315, 154⟩,
  ⟨[18, 6, 2], 18, 2347, 280⟩,
  ⟨([12, 2, 2, 2] ++ List.replicate 6 1), 12, 2377, 385⟩,
  ⟨[7, 4, 4, 2, 2, 1, 1], 9, 2404, 476⟩,
  ⟨[9, 6, 5, 5, 1], 9, 2432, 704⟩,
  ⟨[5, 5, 3, 3, 3, 3, 1], 9, 2475, 416⟩,
  ⟨[8, 8, 8, 5, 2], 8, 2478, 990⟩,
  ⟨[23, 15], 23, 2480, 264⟩,
  ⟨([3] ++ List.replicate 28 1), 31, 2642, 88⟩,
  ⟨[12, 4, 3, 2, 2], 12, 2663, 475⟩,
  ⟨[5, 4, 4, 4, 4, 2, 1], 9, 2684, 450⟩,
  ⟨[6, 6, 3, 2, 1, 1, 1, 1], 10, 2741, 429⟩,
  ⟨([2, 2] ++ List.replicate 28 1), 32, 2822, 90⟩,
  ⟨[29, 3, 1], 29, 2903, 198⟩,
  ⟨([31] ++ List.replicate 5 1), 31, 3008, 187⟩,
  ⟨([3, 3, 3, 2, 2, 2] ++ List.replicate 7 1), 15, 3056, 228⟩,
  ⟨[30, 2, 1, 1], 30, 3196, 208⟩,
  ⟨(List.replicate 6 2 ++ List.replicate 16 1), 24, 3244, 140⟩,
  ⟨([11, 5] ++ List.replicate 9 1), 13, 3302, 462⟩,
  ⟨[26, 15], 26, 3368, 312⟩,
  ⟨([2, 2] ++ List.replicate 31 1), 35, 3401, 99⟩,
  ⟨(List.replicate 6 3 ++ [2, 2, 2, 1, 1]), 13, 3476, 308⟩,
  ⟨([4, 3] ++ List.replicate 18 1), 22, 3544, 176⟩,
  ⟨(List.replicate 17 2 ++ [1]), 20, 3611, 189⟩,
  ⟨([8, 3] ++ List.replicate 6 2 ++ [1]), 11, 3632, 528⟩,
  ⟨([5, 3] ++ List.replicate 16 1), 20, 3698, 210⟩,
  ⟨(List.replicate 6 2 ++ List.replicate 18 1), 26, 3876, 154⟩,
  ⟨([8, 3, 2, 2] ++ List.replicate 7 1), 13, 3928, 440⟩,
  ⟨[6, 4, 3, 3, 3, 2, 1, 1], 10, 3974, 608⟩,
  ⟨([2, 2] ++ List.replicate 34 1), 38, 4034, 108⟩,
  ⟨([3, 3, 3, 3] ++ List.replicate 7 2 ++ [1]), 14, 4064, 330⟩,
  ⟨([10, 8, 6] ++ List.replicate 5 1), 10, 4218, 1155⟩,
  ⟨([7] ++ List.replicate 24 1), 27, 4228, 176⟩,
  ⟨[35, 3, 1], 35, 4238, 240⟩,
  ⟨([4, 3, 2, 2] ++ List.replicate 12 1), 18, 4393, 275⟩,
  ⟨(List.replicate 19 2 ++ [1]), 22, 4852, 230⟩,
  ⟨([37] ++ List.replicate 6 1), 37, 4959, 260⟩,
  ⟨(List.replicate 14 2 ++ List.replicate 7 1), 23, 4973, 225⟩,
  ⟨[16, 5, 5, 3], 16, 5009, 693⟩,
  ⟨(List.replicate 12 2 ++ List.replicate 10 1), 24, 5107, 221⟩,
  ⟨[18, 6, 2, 1, 1], 18, 5109, 616⟩,
  ⟨[6, 5, 4, 3, 2, 2, 1, 1], 10, 5141, 819⟩,
  ⟨([7, 3, 3, 2] ++ List.replicate 8 1), 14, 5279, 510⟩,
  ⟨[30, 23], 30, 5372, 468⟩,
  ⟨[40, 3, 1], 40, 5543, 275⟩,
  ⟨[13, 5, 5, 3, 2], 13, 5708, 1008⟩,
  ⟨([7, 6, 4] ++ List.replicate 8 1), 13, 5828, 665⟩,
  ⟨[9, 3, 3, 3, 2, 2, 2, 2, 1], 11, 5843, 936⟩,
  ⟨(List.replicate 6 3 ++ List.replicate 10 1), 18, 5940, 364⟩,
  ⟨(List.replicate 8 2 ++ List.replicate 19 1), 29, 6077, 216⟩,
  ⟨[13, 5, 5, 4, 2], 13, 6143, 1092⟩,
  ⟨([2, 2] ++ List.replicate 43 1), 47, 6257, 135⟩,
  ⟨([2, 2, 2, 2] ++ List.replicate 32 1), 38, 6513, 175⟩,
  ⟨[27, 2, 2, 1, 1, 1, 1], 27, 6535, 476⟩,
  ⟨[11, 8, 5, 4, 4], 11, 6752, 1716⟩,
  ⟨[14, 11, 9, 2], 14, 6780, 1428⟩,
  ⟨(List.replicate 7 2 ++ List.replicate 23 1), 32, 6852, 220⟩,
  ⟨[4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], 14, 6869, 585⟩,
  ⟨[7, 4, 4, 4, 3, 3, 3, 1], 10, 7220, 1232⟩,
  ⟨([7] ++ List.replicate 5 3 ++ [2, 1, 1, 1]), 12, 7232, 880⟩,
  ⟨([5, 4, 3, 3, 3] ++ List.replicate 7 1), 14, 7343, 663⟩,
  ⟨(List.replicate 17 2 ++ List.replicate 7 1), 26, 7451, 297⟩,
  ⟨([5, 3, 3, 3] ++ List.replicate 12 1), 18, 7593, 495⟩,
  ⟨(List.replicate 5 2 ++ List.replicate 31 1), 38, 7697, 207⟩,
  ⟨([3, 3, 3, 3, 2, 2, 2] ++ List.replicate 11 1), 20, 8064, 440⟩,
  ⟨[73, 1, 1], 73, 8177, 220⟩,
  ⟨[36, 23], 36, 8684, 612⟩,
  ⟨([4] ++ List.replicate 8 3 ++ [2, 2, 1]), 14, 9119, 780⟩,
  ⟨(List.replicate 6 3 ++ [2] ++ List.replicate 11 1), 20, 9216, 504⟩,
  ⟨[37, 31], 37, 9824, 720⟩,
  ⟨([20, 3] ++ List.replicate 16 1), 20, 9938, 990⟩,
  ⟨([7, 3, 3] ++ List.replicate 6 2 ++ [1, 1, 1]), 14, 10169, 990⟩,
  ⟨([10] ++ List.replicate 6 2 ++ List.replicate 9 1), 18, 10954, 836⟩,
  ⟨([12] ++ List.replicate 31 1), 34, 10979, 385⟩,
  ⟨([5, 4] ++ List.replicate 9 2 ++ [1, 1, 1]), 16, 11027, 836⟩,
  ⟨([4, 4, 4, 4, 2, 2, 2] ++ List.replicate 7 1), 16, 11153, 825⟩,
  ⟨(List.replicate 14 2 ++ List.replicate 16 1), 32, 11192, 360⟩,
  ⟨([7, 4, 2, 2, 2, 2] ++ List.replicate 8 1), 16, 11246, 924⟩,
  ⟨[19, 4, 4, 4, 1, 1], 19, 11338, 1265⟩,
  ⟨([5, 3, 3, 2, 2] ++ List.replicate 13 1), 20, 11438, 660⟩,
  ⟨([5, 4, 4, 4] ++ List.replicate 12 1), 18, 11508, 765⟩,
  ⟨(List.replicate 11 2 ++ List.replicate 22 1), 35, 11663, 342⟩,
  ⟨([5, 4, 4, 3] ++ List.replicate 13 1), 19, 12720, 792⟩,
  ⟨[43, 5, 2], 43, 12974, 616⟩,
  ⟨(List.replicate 6 3 ++ List.replicate 17 1), 25, 13052, 560⟩,
  ⟨([2, 2] ++ List.replicate 64 1), 68, 13334, 198⟩,
  ⟨([4, 3, 3, 3, 2, 2, 2] ++ List.replicate 11 1), 20, 13436, 756⟩,
  ⟨(List.replicate 10 3 ++ [2, 2, 2, 2, 1, 1]), 18, 14248, 880⟩,
  ⟨([6, 5, 5, 4, 2] ++ List.replicate 7 1), 14, 14543, 1428⟩,
  ⟨[19, 3, 3, 2, 2, 2, 1, 1, 1], 19, 14816, 1596⟩,
  ⟨(List.replicate 8 2 ++ List.replicate 34 1), 44, 15137, 351⟩,
  ⟨(List.replicate 5 2 ++ List.replicate 46 1), 53, 15497, 297⟩,
  ⟨([4, 4, 2, 2, 2, 2] ++ List.replicate 17 1), 25, 15788, 693⟩,
  ⟨([2, 2] ++ List.replicate 70 1), 74, 15842, 216⟩,
  ⟨[14, 10, 8, 5, 2], 14, 18813, 4025⟩,
  ⟨([47, 2] ++ List.replicate 7 1), 47, 18848, 792⟩,
  ⟨[16, 12, 4, 4, 1, 1], 16, 19808, 3420⟩,
  ⟨[56, 15], 56, 20168, 792⟩,
  ⟨([11, 2] ++ List.replicate 31 1), 35, 20366, 684⟩,
  ⟨[15, 8, 6, 2, 1, 1, 1, 1], 15, 20423, 3465⟩,
  ⟨[117, 1, 1], 117, 20827, 352⟩,
  ⟨[11, 9, 4, 4, 4, 4, 1, 1], 11, 21080, 5544⟩,
  ⟨[61, 4, 2], 61, 21668, 715⟩,
  ⟨(List.replicate 6 2 ++ List.replicate 51 1), 59, 22389, 385⟩,
  ⟨(List.replicate 14 2 ++ List.replicate 28 1), 44, 23264, 540⟩,
  ⟨[55, 8, 1], 55, 23268, 880⟩,
  ⟨[31, 7, 2, 1, 1, 1], 31, 24248, 1672⟩,
  ⟨([7, 4] ++ List.replicate 33 1), 37, 25232, 756⟩,
  ⟨(List.replicate 32 2 ++ [1, 1, 1, 1]), 38, 25679, 693⟩,
  ⟨([5, 3] ++ List.replicate 6 2 ++ List.replicate 17 1), 27, 28143, 1155⟩,
  ⟨[95, 3, 1], 95, 31448, 660⟩,
  ⟨([7, 3, 3, 2] ++ List.replicate 23 1), 29, 31919, 1260⟩,
  ⟨(List.replicate 11 2 ++ List.replicate 43 1), 56, 32726, 594⟩,
  ⟨[27, 9, 3, 2, 2], 27, 33988, 2860⟩,
  ⟨[35, 5, 3, 2, 2], 35, 34496, 2052⟩,
  ⟨[25, 7, 5, 5, 1], 25, 37808, 3420⟩,
  ⟨([9, 6, 4, 4] ++ List.replicate 12 1), 18, 38468, 3080⟩,
  ⟨(List.replicate 38 2 ++ [1, 1, 1, 1]), 44, 40292, 936⟩,
  ⟨([7, 4, 4, 4] ++ List.replicate 8 2 ++ [1, 1]), 16, 41093, 3465⟩,
  ⟨(List.replicate 8 2 ++ List.replicate 61 1), 71, 41651, 594⟩,
  ⟨[5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], 16, 46883, 3705⟩,
  ⟨([11, 2, 2, 2, 2] ++ List.replicate 28 1), 35, 46916, 1584⟩,
  ⟨(List.replicate 10 3 ++ [2] ++ List.replicate 17 1), 30, 47128, 1672⟩,
  ⟨[21, 9, 7, 5, 2], 21, 51538, 6175⟩,
  ⟨(List.replicate 39 2 ++ List.replicate 7 1), 48, 51748, 1100⟩,
  ⟨([7, 3, 3] ++ List.replicate 39 1), 44, 55982, 1386⟩,
  ⟨([55, 4, 2] ++ List.replicate 5 1), 55, 68198, 2508⟩,
  ⟨(List.replicate 13 3 ++ List.replicate 8 2 ++ [1, 1, 1, 1]), 27, 69668, 2772⟩,
  ⟨(List.replicate 14 2 ++ List.replicate 58 1), 74, 72344, 990⟩,
  ⟨([4, 4, 4, 4, 2] ++ List.replicate 35 1), 42, 73958, 1870⟩,
  ⟨([3, 3, 3, 3] ++ List.replicate 8 2 ++ List.replicate 31 1), 45, 88259, 2040⟩,
  ⟨(List.replicate 6 3 ++ List.replicate 52 1), 60, 89772, 1540⟩,
  ⟨(List.replicate 14 2 ++ List.replicate 82 1), 98, 131048, 1350⟩,
  ⟨[90, 6, 4, 1], 90, 164924, 3744⟩]

set_option maxHeartbeats 2000000 in
private def quadFactor (m r : ℕ) : ℕ :=
  match m with
  | 60 => 3
  | 180 => 2
  | 360 => 11
  | 3960 => 7
  | _ => match m, r with
    | 27720, 587 | 27720, 1838 | 27720, 2699 | 27720, 3959 | 27720, 4148 => 2
    | 27720, 4898 | 27720, 5408 | 27720, 5492 | 27720, 5744 | 27720, 5879 => 2
    | 27720, 6038 | 27720, 6758 | 27720, 7598 | 27720, 8243 | 27720, 9839 => 2
    | 27720, 10532 | 27720, 10658 | 27720, 11078 | 27720, 11288 | 27720, 11378 => 2
    | 27720, 11708 | 27720, 12638 | 27720, 12779 | 27720, 13718 | 27720, 13808 => 2
    | 27720, 13814 | 27720, 14144 | 27720, 15698 | 27720, 17219 | 27720, 17678 => 2
    | 27720, 18008 | 27720, 18308 | 27720, 18479 | 27720, 20198 | 27720, 20612 => 2
    | 27720, 20738 | 27720, 21158 | 27720, 21248 | 27720, 21458 | 27720, 21584 => 2
    | 27720, 21587 | 27720, 22439 | 27720, 24392 | 27720, 24518 | 27720, 25238 => 2
    | 27720, 25694 | 27720, 26498 | 27720, 26918 | 27720, 27128 | 27720, 27578 => 2
    | 27720, 1208 | 27720, 1523 | 27720, 1712 | 27720, 2432 | 27720, 2468 => 3
    | 27720, 2837 | 27720, 3107 | 27720, 3224 | 27720, 3818 | 27720, 3827 => 3
    | 27720, 4232 | 27720, 4448 | 27720, 4547 | 27720, 4568 | 27720, 4574 => 3
    | 27720, 4904 | 27720, 4988 | 27720, 5219 | 27720, 6528 | 27720, 6752 => 3
    | 27720, 7067 | 27720, 7739 | 27720, 8768 | 27720, 9048 | 27720, 9524 => 3
    | 27720, 9608 | 27720, 10748 | 27720, 10784 | 27720, 11549 | 27720, 12008 => 3
    | 27720, 13268 | 27720, 13688 | 27720, 14528 | 27720, 14627 | 27720, 15383 => 3
    | 27720, 15662 | 27720, 15707 | 27720, 15992 | 27720, 16328 | 27720, 17084 => 3
    | 27720, 17819 | 27720, 18764 | 27720, 19352 | 27720, 19667 | 27720, 19688 => 3
    | 27720, 19739 | 27720, 20024 | 27720, 21773 | 27720, 21872 | 27720, 22628 => 3
    | 27720, 22637 | 27720, 23222 | 27720, 23384 | 27720, 24149 | 27720, 24608 => 3
    | 27720, 24644 | 27720, 25148 | 27720, 25688 | 27720, 25868 | 27720, 25904 => 3
    | 27720, 26288 | 27720, 26408 | 27720, 26597 | 27720, 27548 | 27720, 27668 => 3
    | 27720, 263 | 27720, 9503 | 27720, 14123 | 27720, 20408 | 27720, 22928 => 5
    | 27720, 23363 | 27720, 25448 | 27720, 25568 => 5
    | 27720, 1187 | 27720, 3539 | 27720, 4619 | 27720, 8579 | 27720, 10448 => 13
    | 27720, 16307 | 27720, 21179 | 27720, 22328 | 27720, 23699 | 27720, 25547 => 13
    | 27720, 26723 => 13
    | 27720, 2348 | 27720, 6128 | 27720, 14459 | 27720, 16208 | 27720, 25008 => 17
    | 27720, 27528 => 17
    | 27720, 10763 | 27720, 24623 => 19
    | 27720, 7928 => 23
    | 55440, 5408 | 55440, 11708 | 55440, 12779 | 55440, 21248 | 55440, 35963 => 2
    | 55440, 44939 | 55440, 45728 | 55440, 46028 => 2
    | 55440, 13808 | 55440, 45398 | 55440, 54848 => 3
    | 55440, 2699 => 13
    | 55440, 13814 | 55440, 53414 => 19
    | 83160, 4904 | 83160, 13688 | 83160, 16328 | 83160, 17819 | 83160, 30188 => 2
    | 83160, 41408 | 83160, 60344 | 83160, 60428 | 83160, 71768 | 83160, 73259 => 2
    | 83160, 83108 => 2
    | 83160, 51104 | 83160, 66224 => 5
    | 83160, 4448 | 83160, 7739 | 83160, 40988 | 83160, 45539 | 83160, 59888 => 13
    | 83160, 75107 => 13
    | 83160, 6752 | 83160, 74792 => 23
    | 110880, 45728 => 2
    | 110880, 11708 => 13
    | 110880, 5408 | 110880, 21248 => 23
    | 138600, 136448 => 3
    | 138600, 53288 | 138600, 81008 | 138600, 108728 => 19
    | 166320, 30188 | 166320, 41408 | 166320, 60428 | 166320, 69248 | 166320, 88064 => 2
    | 166320, 96848 | 166320, 99488 | 166320, 124688 | 166320, 143504 | 166320, 143588 => 2
    | 166320, 154928 | 166320, 166268 => 2
    | 166320, 17819 | 166320, 73259 => 17
    | 332640, 143588 => 2
    | 332640, 41408 | 332640, 69248 | 332640, 99488 | 332640, 263168 | 332640, 291008 => 23
    | 332640, 321248 => 23
    | 360360, 259928 => 2
    | 360360, 204488 | 360360, 343088 => 3
    | 471240, 108168 | 471240, 274488 => 5
    | 720720, 612539 | 720720, 620288 => 2
    | 1053360, 108854 | 1053360, 1011734 => 2
    | 1053360, 900854 | 1053360, 1051334 => 17
    | 1081080, 204488 | 1081080, 337088 | 1081080, 710819 | 1081080, 925208 | 1081080, 1057808 => 17
    | 1441440, 612539 => 3
    | 2633400, 607688 => 3
    | 2633400, 1162088 => 13
    | 2633400, 1439288 | 2633400, 2548088 => 23
    | _, _ => 0

private def quadCoverageBlock (start : ℕ) : Bool :=
  (List.range' start 10).all (fun r => checkCover quadCertificate 4 quadFactor 8 60 r)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem quad_coverage_block {j : ℕ} (hj : j < 6) :
    quadCoverageBlock (10 * j) = true := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem quad_coverage (n : ℕ) :
    4 ≤ (quadCertificate.filter (·.matches n)).length := by
  let r := n % 60
  have hr : r < 60 := Nat.mod_lt _ (by decide)
  have hj : r / 10 < 6 := by omega
  have hm : r ∈ List.range' (10 * (r / 10)) 10 := by
    rw [List.mem_range'_1]
    omega
  apply checkCover_sound quadCertificate 4 quadFactor n 8 60 (by decide)
  exact List.all_eq_true.mp (quad_coverage_block hj) r hm

private def quadValidityBlock (start : ℕ) : Bool :=
  (((seed :: quadCertificate).drop start).take 55).all (fun f => decide (f.Valid 164924))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
private theorem quad_valid_block {j : ℕ} (hj : j < 8) :
    quadValidityBlock (55 * j) = true := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem quad_valid {f : Family} (hf : f ∈ seed :: quadCertificate) : f.Valid 164924 := by
  let fs := seed :: quadCertificate
  have hsize : fs.length = 440 := by decide +kernel
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hf
  change i < fs.length at hi
  let j := i / 55
  let start := 55 * j
  have hj : j < 8 := by omega
  have hs : start ≤ i := by omega
  have hm : f ∈ (fs.drop start).take 55 := by
    apply List.mem_iff_getElem.mpr
    have ht : i - start < ((fs.drop start).take 55).length := by
      rw [List.length_take, List.length_drop]
      omega
    refine ⟨i - start, ht, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have hi' : start + (i - start) = i := by omega
    simpa only [hi'] using he
  exact of_decide_eq_true (List.all_eq_true.mp (quad_valid_block hj) f hm)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem quad_distinct :
    ((seed :: quadCertificate).map (fun f => (fromRows f.rows).cells)).Nodup := by
  apply distinct_of_canonical
  · have hc : (seed :: quadCertificate).all (fun f => decide (CanonicalRows f.rows)) = true := by
      decide +kernel
    exact fun f hf => of_decide_eq_true (List.all_eq_true.mp hc f hf)
  · decide +kernel

/-- Every `n ≥ 164924` is the subdiagram count of at least ten different Young diagrams. -/
theorem ten_le_subdiagramCount_fiber {n : ℕ} (hn : 164924 ≤ n) :
    10 ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  have hcard := count_le_subdiagramCount_fiber hn (fun _ => quad_valid) quad_distinct
  have hcov := quad_coverage n
  omega


section FirstRowMoments

open scoped FinsetFamily

private noncomputable def subdiagramFinset (μ : YoungDiagram) : Finset YoungDiagram :=
  (subdiagrams_finite μ).toFinset

@[simp] private theorem mem_subdiagramFinset {μ ν : YoungDiagram} :
    ν ∈ subdiagramFinset μ ↔ ν ≤ μ := by
  simp [subdiagramFinset]

@[simp] private theorem card_subdiagramFinset (μ : YoungDiagram) :
    (subdiagramFinset μ).card = subdiagramCount μ :=
  (Set.ncard_eq_toFinset_card _ (subdiagrams_finite μ)).symm

/-- Sum of the first-row lengths over all subdiagrams. -/
noncomputable def firstRowSum (μ : YoungDiagram) : ℕ :=
  ∑ ν ∈ subdiagramFinset μ, ν.rowLen 0

/-- A larger diagram has a weakly larger mean first-row length among its subdiagrams. -/
theorem firstRowSum_mul_count_le {μ ν : YoungDiagram} (h : μ ≤ ν) :
    firstRowSum μ * subdiagramCount ν ≤ subdiagramCount μ * firstRowSum ν := by
  classical
  let s := subdiagramFinset μ
  let t := subdiagramFinset ν
  have hi : s ⊼ t ⊆ s := by
    intro a ha
    obtain ⟨b, hb, c, _, rfl⟩ := Finset.mem_infs.mp ha
    exact mem_subdiagramFinset.mpr (inf_le_left.trans (mem_subdiagramFinset.mp hb))
  have hs : s ⊻ t ⊆ t := by
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_sups.mp ha
    exact mem_subdiagramFinset.mpr
      (sup_le ((mem_subdiagramFinset.mp hb).trans h) (mem_subdiagramFinset.mp hc))
  have hh := four_functions_theorem (fun (a : YoungDiagram) => a.rowLen 0) (1 : YoungDiagram → ℕ)
    1 (fun a => a.rowLen 0) (fun _ => Nat.zero_le _) zero_le_one zero_le_one
    (fun _ => Nat.zero_le _) (fun a b => by simpa using rowLen_mono (le_sup_left (b := b)) 0) s t
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  calc
    firstRowSum μ * subdiagramCount ν ≤ (s ⊼ t).card * ∑ a ∈ s ⊻ t, a.rowLen 0 := by
      simpa [firstRowSum, s, t] using hh
    _ ≤ s.card * ∑ a ∈ t, a.rowLen 0 := by
      exact Nat.mul_le_mul (Finset.card_le_card hi) (Finset.sum_le_sum_of_subset hs)
    _ = subdiagramCount μ * firstRowSum ν := by simp [s, t, firstRowSum]

private theorem subdiagramFinset_capWidth (μ : YoungDiagram) (w : ℕ) :
    subdiagramFinset (capWidth w μ) =
      (subdiagramFinset μ).filter (fun ν => ν.rowLen 0 ≤ w) := by
  classical
  ext ν
  simp [le_capWidth_iff]

/-- The progression associated to a tail is determined by its first-row sum and its count. -/
theorem subdiagramCount_prependRow_add_firstRowSum (μ : YoungDiagram) {w : ℕ}
    (hw : μ.rowLen 0 ≤ w) :
    subdiagramCount (prependRow w μ hw) + firstRowSum μ = (w + 1) * subdiagramCount μ := by
  classical
  let s := subdiagramFinset μ
  have hcount : subdiagramCount (prependRow w μ hw) =
      ∑ ν ∈ s, (w + 1 - ν.rowLen 0) := by
    calc
      subdiagramCount (prependRow w μ hw) =
          ∑ k ∈ Finset.range (w + 1), ∑ ν ∈ s, if ν.rowLen 0 ≤ k then 1 else 0 := by
            rw [subdiagramCount_prependRow_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [← card_subdiagramFinset, subdiagramFinset_capWidth, ← Finset.sum_filter]
            simp [s]
      _ = ∑ ν ∈ s, ∑ k ∈ Finset.range (w + 1), if ν.rowLen 0 ≤ k then 1 else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ν _
        rw [← Finset.sum_filter]
        have he : (Finset.range (w + 1)).filter (ν.rowLen 0 ≤ ·) =
            Finset.Ico (ν.rowLen 0) (w + 1) := by
          ext k
          simp [and_comm]
        rw [he]
        simp
  rw [hcount, firstRowSum]
  change (∑ ν ∈ s, (w + 1 - ν.rowLen 0)) + (∑ ν ∈ s, ν.rowLen 0) = _
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ ν ∈ s, (w + 1) := by
      apply Finset.sum_congr rfl
      intro ν hν
      exact Nat.sub_add_cancel ((rowLen_mono (mem_subdiagramFinset.mp hν) 0).trans
        (hw.trans (Nat.le_succ _)))
    _ = _ := by simp [s, mul_comm]

private theorem sublistForall₂_cell_dominates {l₁ l₂ : List (ℕ × ℕ)}
    (h : List.SublistForall₂ (· ≤ ·) l₁ l₂) {x : ℕ × ℕ} (hx : x ∈ l₁) :
    ∃ y ∈ l₂, x ≤ y := by
  induction h with
  | nil => simp at hx
  | @cons a b _ _ hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
  | cons_right _ ih =>
    obtain ⟨y, hy, hxy⟩ := ih hx
    exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- Inclusion is a well-quasi-order on Young diagrams. -/
theorem youngDiagram_wqo : WellQuasiOrdered (fun μ ν : YoungDiagram => μ ≤ ν) := by
  classical
  intro f
  have hc := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)
    (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set (ℕ × ℕ)))
  have hw : WellQuasiOrdered (List.SublistForall₂ (· ≤ · : (ℕ × ℕ) → _ → Prop)) := by
    apply Set.partiallyWellOrderedOn_univ_iff.mp
    simpa using hc
  obtain ⟨i, j, hij, h⟩ := hw fun k => (f k).cells.toList
  refine ⟨i, j, hij, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := sublistForall₂_cell_dominates h (Finset.mem_toList.mpr hx)
  exact (f j).up_left_mem hxy.1 hxy.2 (Finset.mem_toList.mp hy)

private theorem subdiagramCount_strictMono : StrictMono subdiagramCount := by
  intro μ ν h
  exact Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr h) (subdiagrams_finite ν)

/-- A fixed integral part and fixed positive excess in the mean give a finite antichain. -/
theorem finite_firstRowSum_eq_mul_add (q r : ℕ) (hr : 0 < r) :
    {μ : YoungDiagram | firstRowSum μ = q * subdiagramCount μ + r}.Finite := by
  apply IsAntichain.finite_of_wellQuasiOrdered _ youngDiagram_wqo
  intro μ hμ ν hν hne hle
  have hlt := subdiagramCount_strictMono (lt_of_le_of_ne hle hne)
  have hh := firstRowSum_mul_count_le hle
  change firstRowSum μ = q * subdiagramCount μ + r at hμ
  change firstRowSum ν = q * subdiagramCount ν + r at hν
  rw [hμ, hν, Nat.add_mul, Nat.mul_add] at hh
  have hcancel : q * subdiagramCount μ * subdiagramCount ν =
      subdiagramCount μ * (q * subdiagramCount ν) := by ac_rfl
  rw [hcancel, Nat.mul_comm (subdiagramCount μ) r] at hh
  have := Nat.mul_lt_mul_of_pos_left hlt hr
  omega

theorem dvd_tailBase_add_iff (μ : YoungDiagram) (r : ℕ) :
    subdiagramCount μ ∣ tailBase μ + r ↔ firstRowSum μ ≡ r [MOD subdiagramCount μ] := by
  have hh := subdiagramCount_prependRow_add_firstRowSum μ (tailWidth_le μ)
  change tailBase μ + firstRowSum μ = _ at hh
  have hsum : (tailBase μ + firstRowSum μ) ≡ 0 [MOD subdiagramCount μ] := by
    rw [Nat.modEq_zero_iff_dvd, hh]
    exact dvd_mul_left _ _
  constructor
  · intro h
    have h₂ : (tailBase μ + r) ≡ 0 [MOD subdiagramCount μ] := Nat.modEq_zero_iff_dvd.mpr h
    exact Nat.ModEq.add_left_cancel' _ (hsum.trans h₂.symm)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((h.add_left _).symm.trans hsum)

/-- Only finitely many tails of bounded mean row length match a fixed negative integer. -/
theorem finite_negative_residue_of_bounded_mean (W r : ℕ) (hr : 0 < r) :
    {μ : YoungDiagram | r < subdiagramCount μ ∧ firstRowSum μ / subdiagramCount μ ≤ W ∧
      subdiagramCount μ ∣ tailBase μ + r}.Finite := by
  have hf := (Finset.range (W + 1)).finite_toSet.biUnion
    (fun q _ => finite_firstRowSum_eq_mul_add q r hr)
  apply hf.subset
  intro μ hμ
  obtain ⟨hlt, hw, hd⟩ := hμ
  have hm : firstRowSum μ % subdiagramCount μ = r := by
    have h := (dvd_tailBase_add_iff μ r).mp hd
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using h
  refine Set.mem_iUnion₂.mpr
    ⟨firstRowSum μ / subdiagramCount μ, Finset.mem_range.mpr (Nat.lt_succ_of_le hw), ?_⟩
  have he := Nat.mod_add_div (firstRowSum μ) (subdiagramCount μ)
  rw [hm] at he
  simpa [add_comm, mul_comm] using he.symm

private theorem firstRowSum_le_width_mul_count (μ : YoungDiagram) :
    firstRowSum μ ≤ μ.rowLen 0 * subdiagramCount μ := by
  classical
  calc
    firstRowSum μ ≤ ∑ _ ∈ subdiagramFinset μ, μ.rowLen 0 :=
      Finset.sum_le_sum fun _ hν => rowLen_mono (mem_subdiagramFinset.mp hν) 0
    _ = _ := by simp [mul_comm]

/-- In particular, bounding the width of the tails leaves only finitely many matches. -/
theorem finite_negative_residue_of_bounded_width (W r : ℕ) (hr : 0 < r) :
    {μ : YoungDiagram | μ.rowLen 0 ≤ W ∧ subdiagramCount μ ∣ tailBase μ + r}.Finite := by
  have hsmall : {μ : YoungDiagram | subdiagramCount μ ≤ r}.Finite := by
    apply ((Finset.range (r + 1)).finite_toSet.biUnion
      (fun k _ => subdiagramCount_fiber_finite k)).subset
    intro μ hμ
    exact Set.mem_iUnion₂.mpr ⟨subdiagramCount μ, Finset.mem_range.mpr (Nat.lt_succ_of_le hμ), rfl⟩
  apply (hsmall.union (finite_negative_residue_of_bounded_mean W r hr)).subset
  rintro μ ⟨hw, hd⟩
  by_cases h : r < subdiagramCount μ
  · refine Or.inr ⟨h, Nat.div_le_of_le_mul ?_, hd⟩
    exact (firstRowSum_le_width_mul_count μ).trans
      (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (subdiagramCount μ) hw)
  · exact Or.inl (Nat.le_of_not_gt h)

/-- Any finite collection of tails of width at most `W` has uniformly bounded coverage
on arbitrarily large integers. The bound depends only on `W`. -/
theorem bounded_width_cover_obstruction (W : ℕ) :
    ∃ k : ℕ, ∀ (tails : Finset YoungDiagram), (∀ μ ∈ tails, μ.rowLen 0 ≤ W) →
      ∀ N : ℕ, ∃ n ≥ N, Set.ncard {μ | μ ∈ tails ∧ tailMatches μ n} ≤ k := by
  let s : Set YoungDiagram := {μ | μ.rowLen 0 ≤ W ∧ subdiagramCount μ ∣ tailBase μ + 1}
  have hs : s.Finite := finite_negative_residue_of_bounded_width W 1 Nat.zero_lt_one
  refine ⟨s.ncard, fun tails ht N => ?_⟩
  let M := ∏ μ ∈ tails, subdiagramCount μ
  have hM : 0 < M := by
    apply Nat.pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro μ _
    exact (Nat.zero_lt_succ _ |>.trans_le (rowLen_succ_le_subdiagramCount μ)).ne'
  let n := (N + 1) * M - 1
  have hle : N + 1 ≤ (N + 1) * M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 1) hM
  refine ⟨n, by dsimp [n]; omega, Set.ncard_le_ncard ?_ hs⟩
  rintro μ ⟨hμ, hm⟩
  have hd : subdiagramCount μ ∣ n + 1 := by
    have hprod : subdiagramCount μ ∣ M := Finset.dvd_prod_of_mem subdiagramCount hμ
    have hn : n + 1 = (N + 1) * M := by dsimp [n]; omega
    rw [hn]
    exact dvd_mul_of_dvd_right hprod _
  exact ⟨ht μ hμ, Nat.modEq_zero_iff_dvd.mp
    ((hm.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩

end FirstRowMoments

section RowAndColumnExtensions

private theorem dropFirstRow_width_le (μ : YoungDiagram) :
    (dropFirstRow μ).rowLen 0 ≤ μ.rowLen 0 := by
  apply Nat.le_of_not_gt
  intro h
  have hc : (0, μ.rowLen 0) ∈ dropFirstRow μ := YoungDiagram.mem_iff_lt_rowLen.mpr h
  have ht := μ.up_left_mem (show 0 ≤ 1 by decide) le_rfl (mem_dropFirstRow.mp hc)
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp ht)

private theorem colLen_dropFirstRow (μ : YoungDiagram) (j : ℕ) :
    (dropFirstRow μ).colLen j = μ.colLen j - 1 := by
  apply eq_of_lt_iff_lt
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_dropFirstRow, YoungDiagram.mem_iff_lt_colLen]
  omega

/-- Remove the first column and shift the other columns left. -/
noncomputable def dropFirstCol (μ : YoungDiagram) : YoungDiagram :=
  (dropFirstRow μ.transpose).transpose

/-- Widen the first row, leaving all the rows below it as before. -/
noncomputable def extendRow (μ : YoungDiagram) (a : ℕ) : YoungDiagram :=
  prependRow (μ.rowLen 0 + a) (dropFirstRow μ)
    ((dropFirstRow_width_le μ).trans (Nat.le_add_right _ _))

/-- Lengthen the first column by `b` cells. -/
noncomputable def extendCol (μ : YoungDiagram) (b : ℕ) : YoungDiagram :=
  (extendRow μ.transpose b).transpose

private theorem mem_extendRow {μ : YoungDiagram} {a i j : ℕ} :
    (i, j) ∈ extendRow μ a ↔ (i, j) ∈ μ ∨ (i = 0 ∧ j < μ.rowLen 0 + a) := by
  cases i with
  | zero =>
    simp only [extendRow, YoungDiagram.mem_iff_lt_rowLen, rowLen_prependRow, true_and]
    omega
  | succ i =>
    simp [extendRow]

private theorem mem_extendCol {μ : YoungDiagram} {b i j : ℕ} :
    (i, j) ∈ extendCol μ b ↔ (i, j) ∈ μ ∨ (j = 0 ∧ i < μ.colLen 0 + b) := by
  simp only [extendCol, YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_extendRow,
    YoungDiagram.rowLen_transpose]

private theorem dropFirstRow_extendCol {μ : YoungDiagram} (hμ : 0 < μ.colLen 0) (b : ℕ) :
    dropFirstRow (extendCol μ b) = extendCol (dropFirstRow μ) b := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp only [mem_dropFirstRow, mem_extendCol, colLen_dropFirstRow]
  have h : i + 1 < μ.colLen 0 + b ↔ i < μ.colLen 0 - 1 + b := by omega
  rw [h]

theorem subdiagramCount_extendRow (μ : YoungDiagram) (a : ℕ) :
    subdiagramCount (extendRow μ a) = subdiagramCount μ + a * subdiagramCount (dropFirstRow μ) := by
  unfold extendRow
  rw [subdiagramCount_prependRow_add _ (dropFirstRow_width_le μ), prepend_dropFirstRow rfl]

theorem subdiagramCount_extendCol (μ : YoungDiagram) (b : ℕ) :
    subdiagramCount (extendCol μ b) = subdiagramCount μ + b * subdiagramCount (dropFirstCol μ) := by
  simp only [extendCol, dropFirstCol, subdiagramCount_transpose, subdiagramCount_extendRow]

/-- Extending the first row and column of a nonempty core gives a bilinear subdiagram count. -/
theorem subdiagramCount_extend_arms (μ : YoungDiagram) (hμ : 0 < μ.colLen 0) (a b : ℕ) :
    subdiagramCount (extendRow (extendCol μ b) a) =
      subdiagramCount μ + a * subdiagramCount (dropFirstRow μ) +
        b * subdiagramCount (dropFirstCol μ) +
        a * b * subdiagramCount (dropFirstCol (dropFirstRow μ)) := by
  rw [subdiagramCount_extendRow, subdiagramCount_extendCol, dropFirstRow_extendCol hμ,
    subdiagramCount_extendCol]
  ring

/-- A count in the two-parameter family is equivalent to a factorization with prescribed
congruences for both factors. The equality is written without truncated subtraction. -/
theorem exists_arm_extensions_iff (μ : YoungDiagram) (hμ : 0 < μ.colLen 0) (n : ℕ) :
    let u := subdiagramCount (dropFirstRow μ)
    let v := subdiagramCount (dropFirstCol μ)
    let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
    (∃ a b, subdiagramCount (extendRow (extendCol μ b) a) = n) ↔
      ∃ x y, u ≤ x ∧ v ≤ y ∧ u ≡ x [MOD w] ∧ v ≡ y [MOD w] ∧
        w * n + u * v = w * subdiagramCount μ + x * y := by
  dsimp only
  let u := subdiagramCount (dropFirstRow μ)
  let v := subdiagramCount (dropFirstCol μ)
  let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
  change (∃ a b, subdiagramCount (extendRow (extendCol μ b) a) = n) ↔
    ∃ x y, u ≤ x ∧ v ≤ y ∧ u ≡ x [MOD w] ∧ v ≡ y [MOD w] ∧
      w * n + u * v = w * subdiagramCount μ + x * y
  have he (a b : ℕ) :
      w * subdiagramCount (extendRow (extendCol μ b) a) + u * v =
        w * subdiagramCount μ + (u + w * b) * (v + w * a) := by
    rw [subdiagramCount_extend_arms μ hμ]
    change w * (subdiagramCount μ + a * u + b * v + a * b * w) + u * v = _
    ring
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨u + w * b, v + w * a, Nat.le_add_right _ _, Nat.le_add_right _ _, ?_, ?_, he a b⟩
    · exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
    · exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
  · rintro ⟨x, y, hx, hy, hxm, hym, hxy⟩
    obtain ⟨b, hb⟩ := (Nat.modEq_iff_dvd' hx).mp hxm
    obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' hy).mp hym
    have hxu : x = u + w * b := by omega
    have hyv : y = v + w * a := by omega
    rw [hxu, hyv] at hxy
    have hc := Nat.add_right_cancel ((he a b).trans hxy.symm)
    have hpos : 0 < w := (Nat.zero_lt_succ _).trans_le (rowLen_succ_le_subdiagramCount _)
    exact ⟨a, b, Nat.eq_of_mul_eq_mul_left hpos hc⟩

end RowAndColumnExtensions

section IntegralResidues

open Pell

private theorem pell_pow_growth {D : ℤ} (hD : 0 < D) {s : Solution₁ D}
    (hx : 1 < s.x) (hy : 0 < s.y) (n : ℕ) :
    (n : ℤ) + 1 ≤ (s ^ n).x ∧ 0 ≤ (s ^ n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul, Nat.cast_succ]
    have ha : 1 ≤ (s ^ n).x := by have := ih.1; omega
    have hp := mul_pos (show 0 < (s ^ n).x by omega) (show 0 < s.x - 1 by omega)
    have hn := mul_nonneg hD.le (mul_nonneg ih.2 hy.le)
    have hs := add_nonneg (mul_nonneg (show 0 ≤ (s ^ n).x by omega) hy.le)
      (mul_nonneg ih.2 (show 0 ≤ s.x by omega))
    constructor
    · nlinarith [show 1 ≤ (s ^ n).x * (s.x - 1) by omega]
    · exact hs

private theorem exists_pell_congruent_one {D : ℤ} (hD : 0 < D) (hDsq : ¬IsSquare D)
    (L : ℕ) [NeZero L] :
    ∃ s : Solution₁ D, 1 < s.x ∧ 0 < s.y ∧ s.x ≡ 1 [ZMOD (L : ℤ)] ∧
      s.y ≡ 0 [ZMOD (L : ℤ)] := by
  obtain ⟨g, hgx, hgy⟩ := Solution₁.exists_pos_of_not_isSquare hD hDsq
  let f (n : ℕ) : ZMod L × ZMod L := (((g ^ n).x : ZMod L), ((g ^ n).y : ZMod L))
  obtain ⟨m, n, hmn, heq⟩ :=
    Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := f) (fun _ => Set.mem_univ _)
  have hx : (g ^ n).x ≡ (g ^ m).x [ZMOD (L : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ L).mp (congrArg Prod.fst heq.symm)
  have hy : (g ^ n).y ≡ (g ^ m).y [ZMOD (L : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ L).mp (congrArg Prod.snd heq.symm)
  have hp : g ^ n * (g ^ m)⁻¹ = g ^ (n - m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hmn.le, pow_add, mul_inv_cancel_right]
  have hx' : ((g ^ n) * (g ^ m)⁻¹).x ≡ ((g ^ m) * (g ^ m)⁻¹).x [ZMOD (L : ℤ)] := by
    simp only [Solution₁.x_mul]
    exact (hx.mul_right _).add ((hy.mul_right _).mul_left _)
  have hy' : ((g ^ n) * (g ^ m)⁻¹).y ≡ ((g ^ m) * (g ^ m)⁻¹).y [ZMOD (L : ℤ)] := by
    simp only [Solution₁.y_mul]
    exact (hx.mul_right _).add (hy.mul_right _)
  rw [hp, mul_inv_cancel, Solution₁.x_one] at hx'
  rw [hp, mul_inv_cancel, Solution₁.y_one] at hy'
  have hδ : 0 < n - m := Nat.sub_pos_of_lt hmn
  have hlarge := (pell_pow_growth hD hgx hgy (n - m)).1
  have hxpos : 1 < (g ^ (n - m)).x := by omega
  have hypos : 0 < (g ^ (n - m)).y := by
    have hy₀ := (pell_pow_growth hD hgx hgy (n - m)).2
    by_contra! hz
    have he : (g ^ (n - m)).y = 0 := le_antisymm hz hy₀
    have hh := (g ^ (n - m)).prop
    rw [he] at hh
    nlinarith
  exact ⟨g ^ (n - m), hxpos, hypos, hx', hy'⟩

/-- A positive Pell-type solution can be made arbitrarily large in the same congruence class. -/
private theorem pell_orbit {D : ℤ} (hD : 0 < D) (hDsq : ¬IsSquare D)
    (L : ℕ) [NeZero L] (u₀ z₀ : ℤ) (hu₀ : 0 < u₀) (hz₀ : 0 < z₀) (N : ℕ) :
    ∃ u z : ℤ, u₀ + (N : ℤ) ≤ u ∧ z₀ ≤ z ∧ u ≡ u₀ [ZMOD (L : ℤ)] ∧
      z ≡ z₀ [ZMOD (L : ℤ)] ∧ u ^ 2 - D * z ^ 2 = u₀ ^ 2 - D * z₀ ^ 2 := by
  obtain ⟨s, hx, hy, hxm, hym⟩ := exists_pell_congruent_one hD hDsq L
  have hs (n : ℕ) :
      (s ^ n).x ≡ 1 [ZMOD (L : ℤ)] ∧ (s ^ n).y ≡ 0 [ZMOD (L : ℤ)] := by
    induction n with
    | zero => simp [Int.ModEq.refl]
    | succ n ih =>
      rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
      constructor
      · simpa using (ih.1.mul hxm).add (((ih.2.mul hym)).mul_left D)
      · simpa using (ih.1.mul hym).add (ih.2.mul hxm)
  let x := (s ^ N).x
  let y := (s ^ N).y
  have hxy := pell_pow_growth hD hx hy N
  have hm := hs N
  have hx' : (N : ℤ) + 1 ≤ x := hxy.1
  have hy' : 0 ≤ y := hxy.2
  have hu : u₀ + (N : ℤ) ≤ u₀ * x + D * (z₀ * y) := by
    have ha := mul_le_mul_of_nonneg_left hx' hu₀.le
    have hb := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ u₀ by omega)
      (show 0 ≤ (N : ℤ) by positivity)
    nlinarith [mul_nonneg hD.le (mul_nonneg hz₀.le hy')]
  have hz : z₀ ≤ u₀ * y + z₀ * x := by
    have hb : 1 ≤ x := by omega
    simpa only [zero_add, mul_one] using
      add_le_add (mul_nonneg hu₀.le hy') (mul_le_mul_of_nonneg_left hb hz₀.le)
  refine ⟨u₀ * x + D * (z₀ * y), u₀ * y + z₀ * x, hu, hz, ?_, ?_, ?_⟩
  · simpa using (hm.1.mul_left u₀).add ((hm.2.mul_left z₀).mul_left D)
  · simpa using (hm.2.mul_left u₀).add (hm.1.mul_left z₀)
  · calc
      _ = (u₀ ^ 2 - D * z₀ ^ 2) * (x ^ 2 - D * y ^ 2) := by ring
      _ = _ := by rw [show x ^ 2 - D * y ^ 2 = 1 from (s ^ N).prop, mul_one]

/-- The positive branch of a negative-norm Pell orbit can start with either sign
of the first coordinate, provided the second coordinate is positive. -/
private theorem pell_orbit_from_signed_seed {D : ℤ} (hD : 0 < D) (hDsq : ¬ IsSquare D)
    (L : ℕ) [NeZero L] (u₀ z₀ : ℤ) (hz₀ : 0 < z₀)
    (hsign : 0 < u₀ ∨ u₀ ^ 2 < D * z₀ ^ 2) (N : ℕ) :
    ∃ u z : ℤ, u₀ + (N : ℤ) ≤ u ∧ 0 < z ∧ u ≡ u₀ [ZMOD (L : ℤ)] ∧
      z ≡ z₀ [ZMOD (L : ℤ)] ∧ u ^ 2 - D * z ^ 2 = u₀ ^ 2 - D * z₀ ^ 2 := by
  by_cases hu₀ : 0 < u₀
  · obtain ⟨u, z, hu, hz, hum, hzm, hn⟩ := pell_orbit hD hDsq L u₀ z₀ hu₀ hz₀ N
    exact ⟨u, z, hu, hz₀.trans_le hz, hum, hzm, hn⟩
  have hneg : 1 ≤ D * z₀ ^ 2 - u₀ ^ 2 := by have := hsign.resolve_left hu₀; omega
  obtain ⟨s, hxs, hys, hxmod, hymod⟩ := exists_pell_congruent_one hD hDsq L
  obtain ⟨x, y, hxg, hyg, hxms, hyms, hxy⟩ := pell_orbit hD hDsq L s.x s.y
    (by omega) hys ((D * z₀ ^ 2).natAbs + 1)
  have hx : 1 ≤ x := by omega
  have hy : 0 < y := hys.trans_le hyg
  have hxg' : D * z₀ ^ 2 + 1 ≤ x := by
    push_cast at hxg
    rw [abs_of_nonneg (mul_nonneg hD.le (sq_nonneg _))] at hxg
    omega
  rw [show s.x ^ 2 - D * s.y ^ 2 = 1 from s.prop] at hxy
  let u₁ := u₀ * x + D * (z₀ * y)
  let z₁ := u₀ * y + z₀ * x
  have hu₁ : 0 < u₁ := by
    have hprod : 0 ≤ D * (z₀ * y) := by positivity
    have hsq : (-u₀ * x) ^ 2 < (D * (z₀ * y)) ^ 2 := by
      have he : (D * (z₀ * y)) ^ 2 - (-u₀ * x) ^ 2 =
          (D * z₀ ^ 2 - u₀ ^ 2) * x ^ 2 - D * z₀ ^ 2 := by
        linear_combination D * z₀ ^ 2 * (-hxy)
      have hx2 : x ≤ x ^ 2 := by
        nlinarith only [mul_nonneg (show 0 ≤ x - 1 by omega) (show 0 ≤ x by omega)]
      have hh := mul_le_mul_of_nonneg_right hneg (sq_nonneg x)
      nlinarith only [he, hx2, hxg', hh]
    have he : -u₀ * x < D * (z₀ * y) := by
      by_contra! hle
      exact (not_le_of_gt hsq) (pow_le_pow_left₀ hprod hle 2)
    dsimp only [u₁]
    linarith only [he]
  have hz₁ : 0 < z₁ := by
    have hprod : 0 ≤ z₀ * x := by positivity
    have hsq : (-u₀ * y) ^ 2 < (z₀ * x) ^ 2 := by
      have he : (z₀ * x) ^ 2 - (-u₀ * y) ^ 2 =
          z₀ ^ 2 + (D * z₀ ^ 2 - u₀ ^ 2) * y ^ 2 := by
        linear_combination z₀ ^ 2 * hxy
      nlinarith only [he, sq_pos_of_pos hz₀, mul_nonneg (show 0 ≤ D * z₀ ^ 2 - u₀ ^ 2 by omega) (sq_nonneg y)]
    have he : -u₀ * y < z₀ * x := by
      by_contra! hle
      exact (not_le_of_gt hsq) (pow_le_pow_left₀ hprod hle 2)
    dsimp only [z₁]
    linarith only [he]
  have hu₁m : u₁ ≡ u₀ [ZMOD (L : ℤ)] := by
    simpa only [u₁, mul_one, mul_zero, add_zero] using
      ((hxms.trans hxmod).mul_left u₀).add (((hyms.trans hymod).mul_left z₀).mul_left D)
  have hz₁m : z₁ ≡ z₀ [ZMOD (L : ℤ)] := by
    simpa only [z₁, mul_one, mul_zero, zero_add] using
      ((hyms.trans hymod).mul_left u₀).add ((hxms.trans hxmod).mul_left z₀)
  have hn₁ : u₁ ^ 2 - D * z₁ ^ 2 = u₀ ^ 2 - D * z₀ ^ 2 := by
    dsimp only [u₁, z₁]
    linear_combination (u₀ ^ 2 - D * z₀ ^ 2) * hxy
  obtain ⟨u, z, hu, hz, hum, hzm, hn⟩ := pell_orbit hD hDsq L u₁ z₁ hu₁ hz₁ N
  exact ⟨u, z, by omega, hz₁.trans_le hz, hum.trans hu₁m, hzm.trans hz₁m, hn.trans hn₁⟩

private theorem sum_firstRow_function_prependRow (F : ℕ → ℕ) (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    (∑ ν ∈ subdiagramFinset (prependRow w μ hw), F (ν.rowLen 0)) =
      ∑ k ∈ Finset.range (w + 1), F k * subdiagramCount (capWidth k μ) := by
  classical
  let capSub (k : Fin (w + 1)) := Set.Iic (capWidth k.val μ)
  let : Fintype (Set.Iic (prependRow w μ hw)) := (subdiagrams_finite _).fintype
  let (k : Fin (w + 1)) : Fintype (capSub k) := (subdiagrams_finite _).fintype
  let f (ν : Set.Iic (prependRow w μ hw)) := F (ν.val.rowLen 0)
  let g (p : Σ k, capSub k) := F p.1.val
  calc
    _ = ∑ ν, f ν :=
      Finset.sum_subtype _ (fun _ => mem_subdiagramFinset) _
    _ = ∑ p, g p :=
      Fintype.sum_equiv (subdiagrams_prependRow_equiv μ hw) f g fun _ => rfl
    _ = ∑ k : Fin (w + 1), ∑ _ : capSub k, F k.val := Fintype.sum_sigma g
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      congr 1
      exact Nat.card_eq_fintype_card.symm

private theorem firstRowSum_prependRow (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    firstRowSum (prependRow w μ hw) =
      ∑ k ∈ Finset.range (w + 1), k * subdiagramCount (capWidth k μ) :=
  sum_firstRow_function_prependRow id μ hw

private theorem subdiagramCount_capWidth_two_rows (b k : ℕ) :
    subdiagramCount (capWidth k (fromRows [b, 1])) = 2 * min k b + 1 := by
  rw [subdiagramCount_capWidth_fromRows]
  simp only [countRows]
  generalize min k b = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega, Finset.sum_range_succ, ih]
    simp
    omega

private theorem count_width_capped_sum {a b : ℕ} (h : b ≤ a) :
    (∑ k ∈ Finset.range (a + 1), (2 * min k b + 1)) + b * (b + 1) =
      (a + 1) * (2 * b + 1) := by
  induction a, h using Nat.le_induction with
  | base =>
    have hh : (∑ k ∈ Finset.range (b + 1), (2 * min k b + 1)) =
        ∑ k ∈ Finset.range (b + 1), (2 * k + 1) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    rw [hh]
    clear hh
    have he : (∑ k ∈ Finset.range (b + 1), (2 * k + 1)) = (b + 1) ^ 2 := by
      induction b with
      | zero => decide
      | succ n ih =>
        rw [show n.succ + 1 = (n + 1) + 1 by omega, Finset.sum_range_succ, ih]
        ring
    rw [he]
    ring
  | succ n hn ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega, Finset.sum_range_succ,
      min_eq_right (hn.trans (Nat.le_succ n)), add_right_comm, ih]
    ring

private theorem firstRowSum_width_capped_sum {a b : ℕ} (h : b ≤ a) :
    6 * (∑ k ∈ Finset.range (a + 1), k * (2 * min k b + 1)) + 2 * b ^ 3 =
      3 * (2 * b + 1) * a * (a + 1) + 2 * b := by
  induction a, h using Nat.le_induction with
  | base =>
    have hh : (∑ k ∈ Finset.range (b + 1), k * (2 * min k b + 1)) =
        ∑ k ∈ Finset.range (b + 1), k * (2 * k + 1) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    rw [hh]
    clear hh
    have he : 6 * (∑ k ∈ Finset.range (b + 1), k * (2 * k + 1)) =
        b * (b + 1) * (4 * b + 5) := by
      induction b with
      | zero => decide
      | succ n ih =>
        rw [show n.succ + 1 = (n + 1) + 1 by omega, Finset.sum_range_succ, mul_add, ih]
        ring
    rw [he]
    ring
  | succ n hn ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega, Finset.sum_range_succ,
      min_eq_right (hn.trans (Nat.le_succ n)), mul_add, add_right_comm, ih]
    ring

private theorem three_rows_moments (a b : ℕ) (hab : b ≤ a) :
    subdiagramCount (fromRows [a, b, 1]) + b * (b + 1) = (a + 1) * (2 * b + 1) ∧
    6 * firstRowSum (fromRows [a, b, 1]) + 2 * b ^ 3 = 3 * (2 * b + 1) * a * (a + 1) + 2 * b := by
  have hw : (fromRows [b, 1]).rowLen 0 ≤ a := by simpa only [rowLen_fromRows_cons] using hab
  have he : fromRows [a, b, 1] = prependRow a (fromRows [b, 1]) hw := by
    change prependRow a (capWidth a (fromRows [b, 1])) _ = _
    congr 1
    exact capWidth_eq_self hw
  rw [he, subdiagramCount_prependRow_sum, firstRowSum_prependRow]
  simp_rw [subdiagramCount_capWidth_two_rows]
  exact ⟨count_width_capped_sum hab, firstRowSum_width_capped_sum hab⟩

section PellResidueLifting

open Pell

private def threeRowsScaledEquation (d R l a b : ℤ) : Prop :=
  let q := 2 * b + 1
  let x := 4 * (a + 1) - q
  x * (3 * d * x + 96 * R - l * q) = d * q ^ 2 + l + 2 * d

private theorem scaled_discriminant_not_square {d l : ℤ} (hd : 0 < d)
    (hl : 6 * d ^ 2 ≤ l) : ¬ IsSquare (l ^ 2 + 12 * d ^ 2) := by
  rintro ⟨t, ht⟩
  have he : |t| ^ 2 = l ^ 2 + 12 * d ^ 2 := by rw [sq_abs, sq, ← ht]
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd.ne'
  have hl₀ : 0 ≤ l := by linarith
  have hl' : l < |t| := by
    by_contra! hle
    have h := pow_le_pow_left₀ (abs_nonneg t) hle 2
    rw [he] at h
    linarith
  have h := pow_le_pow_left₀ (show 0 ≤ l + 1 by omega) (show l + 1 ≤ |t| by omega) 2
  rw [he] at h
  nlinarith

set_option maxHeartbeats 1000000 in
/-- A signed seed on the growing branch of the Pell equation yields arbitrarily
large genuine three-row diagrams. The squared gap for the row order has positive
leading coefficient exactly when `2 * den < l`. -/
private theorem lift_threeRowsScaledEquation_from_signed_seed (den : ℕ) (hden : 0 < den) (R l : ℤ)
    (hl : 2 * (den : ℤ) < l) (hnonsquare : ¬ IsSquare (l ^ 2 + 12 * (den : ℤ) ^ 2))
    (a₀ b₀ : ℤ) (hseed : threeRowsScaledEquation den R l a₀ b₀)
    (hz₀ : 0 < 6 * (den : ℤ) * (4 * (a₀ + 1) - (2 * b₀ + 1)) + 96 * R - l * (2 * b₀ + 1))
    (hbranch : let D := l ^ 2 + 12 * (den : ℤ) ^ 2
      let u := D * (2 * b₀ + 1) - 96 * R * l
      let z := 6 * (den : ℤ) * (4 * (a₀ + 1) - (2 * b₀ + 1)) + 96 * R - l * (2 * b₀ + 1)
      0 < u ∨ u ^ 2 < D * z ^ 2)
    (P : ℕ) (hP : 0 < P) (N : ℕ) :
    ∃ a b : ℕ, N ≤ b ∧ b ≤ a ∧ a₀ ≡ (a : ℤ) [ZMOD (P : ℤ)] ∧
      b₀ ≡ (b : ℤ) [ZMOD (P : ℤ)] ∧ threeRowsScaledEquation den R l a b := by
  let d : ℤ := den
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hden
  let D := l ^ 2 + 12 * d ^ 2
  let B := 96 * R * l
  let C := (96 * R) ^ 2 + 12 * d * (l + 2 * d)
  let q₀ := 2 * b₀ + 1
  let x₀ := 4 * (a₀ + 1) - q₀
  let u₀ := D * q₀ - B
  let z₀ := 6 * d * x₀ + 96 * R - l * q₀
  have hD : 0 < D := by dsimp [D]; positivity
  have hDsq : ¬ IsSquare D := hnonsquare
  have hs : u₀ ^ 2 - D * z₀ ^ 2 = B ^ 2 - D * C := by
    change x₀ * (3 * d * x₀ + 96 * R - l * q₀) = d * q₀ ^ 2 + l + 2 * d at hseed
    dsimp only [u₀, z₀, B, C]
    have hD' : D = l ^ 2 + 12 * d ^ 2 := rfl
    linear_combination -12 * d * D * hseed + D * q₀ ^ 2 * hD'
  let A := 6 * d - l
  let v := 12 * d + 96 * R
  let c₁ := 2 * B + 2 * A * v
  let c₀ := v ^ 2 - C
  let bound := c₁.natAbs + c₀.natAbs + 1
  let size := N + b₀.natAbs + bound
  let L := 24 * den * D.natAbs * P
  have hcastL : (L : ℤ) = 24 * d * D * (P : ℤ) := by dsimp [L]; push_cast; rw [abs_of_nonneg hD.le]
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hden) (Int.natAbs_pos.mpr hD.ne')) hP
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨u, z, hu, hz, hum, hzm, hnorm⟩ :=
    pell_orbit_from_signed_seed hD hDsq L u₀ z₀ hz₀ hbranch (D.natAbs * (2 * size))
  obtain ⟨j, hj⟩ := hum.symm.dvd
  obtain ⟨k, hk⟩ := hzm.symm.dvd
  rw [hcastL] at hj hk
  let q := q₀ + 24 * d * (P : ℤ) * j
  let x := x₀ + 4 * (P : ℤ) * (D * k + l * j)
  have huq : u = D * q - B := by
    dsimp only [q, u₀] at *
    linear_combination hj
  have hzq : z = 6 * d * x + 96 * R - l * q := by
    dsimp only [x, q, z₀] at *
    linear_combination hk
  have hq : q₀ + 2 * (size : ℤ) ≤ q := by
    rw [huq] at hu
    dsimp only [u₀] at hu
    push_cast at hu
    rw [abs_of_nonneg hD.le] at hu
    apply (mul_le_mul_iff_right₀ hD).mp
    nlinarith
  have hzsq : z ^ 2 = D * q ^ 2 - 2 * B * q + C := by
    rw [huq, hs] at hnorm
    have he : D * (z ^ 2 - (D * q ^ 2 - 2 * B * q + C)) = 0 := by
      linear_combination -hnorm
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hD.ne')
  have hcancel : 0 ≤ b₀ + |b₀| := by have := neg_le_abs b₀; omega
  have hqbig : |c₁| + |c₀| + 1 ≤ q := by
    dsimp only [q₀, size, bound] at hq
    simp only [Nat.cast_add, Int.natCast_natAbs, Nat.cast_one] at hq
    have h₁ := abs_nonneg c₁
    have h₀ := abs_nonneg c₀
    omega
  have hqpos : 1 ≤ q := by
    have h₁ := abs_nonneg c₁
    have h₀ := abs_nonneg c₀
    omega
  have hgap : 1 ≤ D - A ^ 2 := by
    have he : D - A ^ 2 = 12 * d * (l - 2 * d) := by dsimp only [D,A]; ring
    rw [he]
    have hp : 0 < 12 * d * (l - 2 * d) := by positivity
    omega
  have hsq : (A * q + v) ^ 2 < z ^ 2 := by
    have he : z ^ 2 - (A * q + v) ^ 2 = (D - A ^ 2) * q ^ 2 - c₁ * q - c₀ := by
      dsimp only [c₁,c₀]
      linear_combination hzsq
    have h₁ := mul_le_mul_of_nonneg_right hgap (sq_nonneg q)
    have h₂ := mul_le_mul_of_nonneg_right hqbig (show 0 ≤ q by omega)
    have h₃ := mul_le_mul_of_nonneg_right (le_abs_self c₁) (show 0 ≤ q by omega)
    have h₄ : c₀ ≤ |c₀| * q := (le_abs_self c₀).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hqpos (abs_nonneg c₀))
    nlinarith only [he,h₁,h₂,h₃,h₄,hqpos]
  have hfit : q + 2 ≤ x := by
    have hzy : A * q + v ≤ z := by
      by_contra! hlt
      exact (not_le_of_gt hsq) (pow_le_pow_left₀ hz.le hlt.le 2)
    dsimp only [A,v] at hzy
    have he : 6*d*(q+2) ≤ 6*d*x := by linarith only [hzy,hzq]
    exact le_of_mul_le_mul_left he (by positivity)
  have hxy : x * (3 * d * x + 96 * R - l * q) = d * q ^ 2 + l + 2 * d := by
    rw [hzq] at hzsq
    dsimp only [D, B, C] at hzsq
    have he : 12 * d * (x * (3 * d * x + 96 * R - l * q) - (d * q ^ 2 + l + 2 * d)) = 0 := by
      linear_combination hzsq
    have hf := (mul_eq_zero.mp he).resolve_left (show 12 * d ≠ 0 by positivity)
    exact sub_eq_zero.mp hf
  let a := (a₀ : ℤ) + (P : ℤ) * (D * k + l * j + 6 * d * j)
  let b := (b₀ : ℤ) + 12 * d * (P : ℤ) * j
  have hqb : q = 2 * b + 1 := by dsimp only [q, q₀, b]; ring
  have hxa : x = 4 * (a + 1) - q := by dsimp only [x, x₀, a, q]; ring
  have hb : (N : ℤ) ≤ b := by
    rw [hqb] at hq
    dsimp only [q₀,size] at hq
    simp only [Nat.cast_add, Int.natCast_natAbs] at hq
    have := Nat.cast_nonneg (α := ℤ) bound
    omega
  have ha : b ≤ a := by omega
  have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hacast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have ham : (a₀ : ℤ) ≡ a [ZMOD (P : ℤ)] := Int.modEq_iff_dvd.mpr
    ⟨D * k + l * j + 6 * d * j, by dsimp only [a]; ring⟩
  have hbm : (b₀ : ℤ) ≡ b [ZMOD (P : ℤ)] := Int.modEq_iff_dvd.mpr
    ⟨12 * d * j, by dsimp only [b]; ring⟩
  refine ⟨a.toNat, b.toNat, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (N : ℤ) ≤ (b.toNat : ℤ) by rwa [hbcast])
  · exact_mod_cast (show (b.toNat : ℤ) ≤ (a.toNat : ℤ) by rwa [hbcast, hacast])
  · rwa [hacast]
  · rwa [hbcast]
  · dsimp only [threeRowsScaledEquation]
    rw [hacast, hbcast, ← hqb, ← hxa]
    exact hxy

private theorem lift_threeRowsScaledEquation (den : ℕ) (hden : 0 < den) (R l : ℤ)
    (hl : 6 * (den : ℤ) ≤ l) (hnonsquare : ¬ IsSquare (l ^ 2 + 12 * (den : ℤ) ^ 2))
    {a₀ b₀ : ℕ} (_hab : b₀ ≤ a₀) (hseed : threeRowsScaledEquation den R l a₀ b₀)
    (hu₀ : 0 < (l ^ 2 + 12 * (den : ℤ) ^ 2) * (2 * (b₀ : ℤ) + 1) - 96 * R * l)
    (hz₀ : 0 < 6 * (den : ℤ) * (4 * ((a₀ : ℤ) + 1) - (2 * (b₀ : ℤ) + 1)) + 96 * R -
      l * (2 * (b₀ : ℤ) + 1))
    (P : ℕ) (hP : 0 < P) (N : ℕ) :
    ∃ a b : ℕ, b₀ + N ≤ b ∧ b ≤ a ∧ a₀ ≡ a [MOD P] ∧ b₀ ≡ b [MOD P] ∧
      threeRowsScaledEquation den R l a b := by
  have hd : 0 < (den : ℤ) := by exact_mod_cast hden
  obtain ⟨a,b,hb,hab,ha,hbm,he⟩ := lift_threeRowsScaledEquation_from_signed_seed den hden R l
    (by omega) hnonsquare a₀ b₀ hseed hz₀ (Or.inl hu₀) P hP (b₀ + N)
  exact ⟨a,b,hb,hab,Int.natCast_modEq_iff.mp ha,Int.natCast_modEq_iff.mp hbm,he⟩

private theorem three_rows_scaled_moment_of_lift_equation (d R : ℤ) {a b : ℕ} (hab : b ≤ a)
    (l : ℤ) (he : threeRowsScaledEquation d R l a b)
    (hk : (24 : ℤ) ∣ (l + 6 * d) * (2 * (b : ℤ) + 1) - 96 * R - 12 * d) :
    (subdiagramCount (fromRows [a,b,1]) : ℤ) ∣ d * firstRowSum (fromRows [a,b,1]) - R := by
  let μ := fromRows [a,b,1]
  have hC : (subdiagramCount μ : ℤ) + (b : ℤ) * (b + 1) =
      ((a : ℤ) + 1) * (2 * (b : ℤ) + 1) := by
    exact_mod_cast (three_rows_moments a b hab).1
  have hS : 6 * (firstRowSum μ : ℤ) + 2 * (b : ℤ) ^ 3 =
      3 * (2 * (b : ℤ) + 1) * (a : ℤ) * ((a : ℤ) + 1) + 2 * (b : ℤ) := by
    exact_mod_cast (three_rows_moments a b hab).2
  let K := (l + 6 * d) * (2 * (b : ℤ) + 1) - 96 * R - 12 * d
  have hh : 4 * (24 * (d * (firstRowSum μ : ℤ) - R) - (subdiagramCount μ : ℤ) * K) = 0 := by
    dsimp only [threeRowsScaledEquation] at he
    dsimp only [K]
    linear_combination 16 * d * hS - 4 * ((l + 6 * d) * (2 * (b : ℤ) + 1) - 96 * R - 12 * d) * hC + (2 * (b : ℤ) + 1) * he
  obtain ⟨t, ht⟩ := hk
  have ht' : K = 24 * t := ht
  rw [ht'] at hh
  have hh' : d * (firstRowSum μ : ℤ) - R = (subdiagramCount μ : ℤ) * t := by
    have he' : 96 * (d * (firstRowSum μ : ℤ) - R - (subdiagramCount μ : ℤ) * t) = 0 := by
      linear_combination hh
    omega
  exact ⟨t, hh'⟩


private theorem tailBase_scaled_modEq {d R : ℤ} (μ : YoungDiagram)
    (h : (subdiagramCount μ : ℤ) ∣ d * (firstRowSum μ : ℤ) - R) :
    d * (tailBase μ : ℤ) ≡ -R [ZMOD (subdiagramCount μ : ℤ)] := by
  have hs : (subdiagramCount μ : ℤ) ∣ (tailBase μ : ℤ) + (firstRowSum μ : ℤ) := by
    rw [← Int.natCast_add, Int.natCast_dvd_natCast]
    change subdiagramCount μ ∣ subdiagramCount (prependRow (tailWidth μ) μ (tailWidth_le μ)) + firstRowSum μ
    rw [subdiagramCount_prependRow_add_firstRowSum]
    exact dvd_mul_left _ _
  have hdiv := (hs.mul_left d).sub h
  rw [Int.modEq_iff_dvd, show -R - d * (tailBase μ : ℤ) =
    -(d * ((tailBase μ : ℤ) + (firstRowSum μ : ℤ)) - (d * (firstRowSum μ : ℤ) - R)) by ring]
  exact hdiv.neg_right

private lemma subdiagramCount_three_rows_modEq {a₀ b₀ a b P : ℕ}
    (hfits₀ : b₀ ≤ a₀) (hfits : b ≤ a) (ha : a₀ ≡ a [MOD P]) (hb : b₀ ≡ b [MOD P]) :
    subdiagramCount (fromRows [a₀,b₀,1]) ≡ subdiagramCount (fromRows [a,b,1]) [MOD P] := by
  have hh := (ha.add_right 1).mul ((hb.mul_left 2).add_right 1)
  rw [← (three_rows_moments a₀ b₀ hfits₀).1, ← (three_rows_moments a b hfits).1] at hh
  exact (hb.mul (hb.add_right 1)).add_right_cancel hh

private structure ThreeRowScaledCore (d : ℕ) (R : ℤ) where
  a : ℕ
  b : ℕ
  l : ℤ
  fits : b ≤ a
  equation : threeRowsScaledEquation d R l a b
  orbit_x_pos : 0 < (l ^ 2 + 12 * (d : ℤ) ^ 2) * (2 * (b : ℤ) + 1) - 96 * R * l
  orbit_y_pos : 0 < 6 * (d : ℤ) * (4 * ((a : ℤ) + 1) - (2 * (b : ℤ) + 1)) + 96 * R -
    l * (2 * (b : ℤ) + 1)
  congruence : (24 : ℤ) ∣ (l + 6 * (d : ℤ)) * (2 * (b : ℤ) + 1) - 96 * R - 12 * (d : ℤ)

private structure ThreeRowScaledSeed (d : ℕ) (R : ℤ) extends ThreeRowScaledCore d R where
  hl : 6 * (d : ℤ) ^ 2 ≤ l

private theorem infinite_scaled_lifts_from_discriminant {d : ℕ} {R : ℤ} (s : ThreeRowScaledCore d R)
    (hd : 0 < d) (hl : 6 * (d : ℤ) ≤ s.l)
    (hnonsquare : ¬ IsSquare (s.l ^ 2 + 12 * (d : ℤ) ^ 2)) (P : ℕ) (hP : 0 < P) :
    {μ : YoungDiagram | (d : ℤ) * (tailBase μ : ℤ) ≡ -R [ZMOD (subdiagramCount μ : ℤ)] ∧
      subdiagramCount (fromRows [s.a,s.b,1]) ≡ subdiagramCount μ [MOD P]}.Infinite := by
  let T : Set YoungDiagram :=
    {μ | (d : ℤ) * (tailBase μ : ℤ) ≡ -R [ZMOD (subdiagramCount μ : ℤ)] ∧
      subdiagramCount (fromRows [s.a,s.b,1]) ≡ subdiagramCount μ [MOD P]}
  intro hf
  obtain ⟨B, hB⟩ := (hf.image fun μ => μ.rowLen 0).bddAbove
  obtain ⟨a, b, hsize, hfits, ha, hb, he⟩ :=
    lift_threeRowsScaledEquation d hd R s.l hl hnonsquare s.fits s.equation s.orbit_x_pos
      s.orbit_y_pos (24 * P) (Nat.mul_pos (by decide) hP) (B + 1)
  have hmod : (s.b : ℤ) ≡ (b : ℤ) [ZMOD 24] := by
    apply Int.natCast_modEq_iff.mpr
    exact hb.of_dvd (dvd_mul_right 24 P)
  have hz := (((hmod.mul_left 2).add_right 1).mul_left (s.l + 6 * (d : ℤ))).sub_right (96 * R)
  have hh := (hz.sub_right (12 * (d : ℤ))).symm.trans (Int.modEq_zero_iff_dvd.mpr s.congruence)
  let μ := fromRows [a,b,1]
  have hμ : μ ∈ T := by
    refine ⟨tailBase_scaled_modEq μ (three_rows_scaled_moment_of_lift_equation d R hfits
      s.l he (Int.modEq_zero_iff_dvd.mp hh)), ?_⟩
    exact (subdiagramCount_three_rows_modEq s.fits hfits ha hb).of_dvd (dvd_mul_left P 24)
  have hw := hB (Set.mem_image_of_mem (fun μ : YoungDiagram => μ.rowLen 0) hμ)
  change μ.rowLen 0 ≤ B at hw
  rw [show μ.rowLen 0 = a from rowLen_fromRows_cons _ _] at hw
  omega

private theorem infinite_scaled_lifts {d : ℕ} {R : ℤ} (s : ThreeRowScaledSeed d R)
    (hd : 0 < d) (P : ℕ) (hP : 0 < P) :
    {μ : YoungDiagram | (d : ℤ) * (tailBase μ : ℤ) ≡ -R [ZMOD (subdiagramCount μ : ℤ)] ∧
      subdiagramCount (fromRows [s.a,s.b,1]) ≡ subdiagramCount μ [MOD P]}.Infinite := by
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hl : 6 * (d : ℤ) ≤ s.l := by
    nlinarith only [s.hl, mul_nonneg hdZ.le (show 0 ≤ (d : ℤ) - 1 by omega)]
  exact infinite_scaled_lifts_from_discriminant s.toThreeRowScaledCore hd hl
    (scaled_discriminant_not_square hdZ s.hl) P hP

private abbrev ThreeRowResidueSeed (r : ℕ) := ThreeRowScaledSeed 1 (r : ℤ)

private theorem infinite_lifts_of_threeRowResidueSeed {r : ℕ} (s : ThreeRowResidueSeed r)
    (P : ℕ) (hP : 0 < P) :
    {μ : YoungDiagram | subdiagramCount μ ∣ tailBase μ + r ∧
      subdiagramCount (fromRows [s.a,s.b,1]) ≡ subdiagramCount μ [MOD P]}.Infinite := by
  apply (infinite_scaled_lifts s (by decide) P hP).mono
  rintro μ ⟨hm, hc⟩
  refine ⟨?_, hc⟩
  rw [Nat.cast_one, one_mul, Int.modEq_iff_dvd, show -(r : ℤ) - (tailBase μ : ℤ) =
    -((tailBase μ : ℤ) + r) by ring, Int.dvd_neg, ← Int.natCast_add, Int.natCast_dvd_natCast] at hm
  exact hm

private def positiveHalfResidueSeed : ThreeRowScaledSeed 2 (-1) where
  a := 480
  b := 63
  l := 84
  hl := by norm_num
  fits := by decide
  equation := by norm_num [threeRowsScaledEquation]
  orbit_x_pos := by norm_num
  orbit_y_pos := by norm_num
  congruence := ⟨511, by norm_num⟩

private def negativeHalfResidueSeed (r : ℕ) (hr : 0 < r) : ThreeRowScaledSeed 2 (r : ℤ) where
  a := r + 3
  b := 2
  l := 24 * (r : ℤ) + 12
  hl := by norm_num; omega
  fits := by omega
  equation := by simp only [threeRowsScaledEquation, Nat.cast_add, Nat.cast_ofNat]; ring
  orbit_x_pos := by
    push_cast
    nlinarith [sq_nonneg (r : ℤ)]
  orbit_y_pos := by push_cast; omega
  congruence := ⟨(r : ℤ) + 4, by push_cast; ring⟩

private theorem infinite_odd_period_scaled_residue (s : ThreeRowScaledSeed 2 r)
    (hp : subdiagramCount (fromRows [s.a,s.b,1]) ≡ 1 [MOD 2]) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime 2 ∧
      2 * (tailBase μ : ℤ) ≡ -r [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  apply (infinite_scaled_lifts s (by decide) 2 (by decide)).mono
  rintro μ ⟨hm, hc⟩
  exact ⟨Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hc.symm.trans hp),
    by simpa only [Nat.cast_ofNat] using hm⟩

/-- Infinitely many odd-period tails have doubled residue one. -/
theorem infinite_positive_half_residue_matches :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime 2 ∧
      2 * (tailBase μ : ℤ) ≡ 1 [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  have hC : subdiagramCount (fromRows [480,63,1]) = 57055 := by
    have h := (three_rows_moments 480 63 (by decide)).1
    generalize subdiagramCount (fromRows [480,63,1]) = C at h ⊢
    norm_num at h
    omega
  have hp : subdiagramCount (fromRows [positiveHalfResidueSeed.a, positiveHalfResidueSeed.b, 1]) ≡
      1 [MOD 2] := by
    change subdiagramCount (fromRows [480,63,1]) ≡ 1 [MOD 2]
    rw [hC]
    decide
  simpa only [neg_neg] using infinite_odd_period_scaled_residue positiveHalfResidueSeed hp

/-- Each strictly negative nonintegral half-integer has infinitely many odd-period tails. -/
theorem infinite_negative_half_residue_matches (r : ℕ) (hr : r % 2 = 1) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime 2 ∧
      2 * (tailBase μ : ℤ) ≡ -(r : ℤ) [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  have hpos : 0 < r := by omega
  apply infinite_odd_period_scaled_residue (negativeHalfResidueSeed r hpos)
  change subdiagramCount (fromRows [r+3,2,1]) ≡ 1 [MOD 2]
  have hC : subdiagramCount (fromRows [r+3,2,1]) = 5*r+14 := by
    have h := (three_rows_moments (r+3) 2 (by omega)).1
    omega
  rw [hC]
  change (5 * r + 14) % 2 = 1 % 2
  omega

private def evenNegativeResidueSeed (t : ℕ) (ht : 0 < t) : ThreeRowResidueSeed (2 * t) where
  a := 2 * t
  b := 1
  l := 72 * (t : ℤ) - 2
  hl := by norm_num; omega
  fits := by omega
  equation := by
    simp only [threeRowsScaledEquation, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  orbit_x_pos := by
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (t : ℤ) by omega) (show 0 ≤ (t : ℤ) by omega)]
  orbit_y_pos := by push_cast; norm_num; omega
  congruence := ⟨(t : ℤ), by push_cast; ring⟩

private def oddNegativeResidueSeed (t : ℕ) : ThreeRowResidueSeed (2 * t + 1) where
  a := 2 * t + 10
  b := 4
  l := 24 * (t : ℤ) + 22
  hl := by norm_num; omega
  fits := by omega
  equation := by
    simp only [threeRowsScaledEquation, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  orbit_x_pos := by
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (t : ℤ) by omega) (show 0 ≤ (t : ℤ) by omega)]
  orbit_y_pos := by push_cast; norm_num; omega
  congruence := ⟨(t : ℤ) + 6, by push_cast; ring⟩

/-- The starting period of the odd-period Pell construction for the residue `-r`. -/
def negativeResidueSeedPeriod (r : ℕ) : ℕ :=
  if r % 2 = 0 then 3 * r + 1 else 9 * r + 70

/-- Every negative integer has infinitely many matching tails with period in the congruence
class of its seed, at any prescribed modulus. -/
theorem infinite_negative_residue_matches_period_modEq (r : ℕ) (hr : 0 < r) (P : ℕ) (hP : 0 < P) :
    {μ : YoungDiagram | subdiagramCount μ ≡ negativeResidueSeedPeriod r [MOD P] ∧
      subdiagramCount μ ∣ tailBase μ + r}.Infinite := by
  have cover (s : ThreeRowResidueSeed r)
      (hs : subdiagramCount (fromRows [s.a,s.b,1]) = negativeResidueSeedPeriod r) :
      {μ : YoungDiagram | subdiagramCount μ ≡ negativeResidueSeedPeriod r [MOD P] ∧
        subdiagramCount μ ∣ tailBase μ + r}.Infinite := by
    apply (infinite_lifts_of_threeRowResidueSeed s P hP).mono
    rintro μ ⟨hm, hc⟩
    exact ⟨hs ▸ hc.symm, hm⟩
  by_cases h : r % 2 = 0
  · obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    have ht : 0 < t := by omega
    apply cover (evenNegativeResidueSeed t ht)
    have hc := (three_rows_moments (2 * t) 1 (by omega)).1
    change subdiagramCount (fromRows [2 * t,1,1]) = negativeResidueSeedPeriod (2 * t)
    rw [negativeResidueSeedPeriod, if_pos h]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = 2 * t + 1 := ⟨r / 2, by omega⟩
    apply cover (oddNegativeResidueSeed t)
    have hc := (three_rows_moments (2 * t + 10) 4 (by omega)).1
    change subdiagramCount (fromRows [2 * t + 10,4,1]) = negativeResidueSeedPeriod (2 * t + 1)
    rw [negativeResidueSeedPeriod, if_neg h]
    omega

private theorem negativeResidueSeedPeriod_pos (r : ℕ) : 0 < negativeResidueSeedPeriod r := by
  unfold negativeResidueSeedPeriod
  split <;> omega

theorem negativeResidueSeedPeriod_mod_six (r : ℕ) : negativeResidueSeedPeriod r ≡ 1 [MOD 6] := by
  unfold negativeResidueSeedPeriod Nat.ModEq
  split <;> omega

end PellResidueLifting

/-- Every fixed negative integer is matched by infinitely many distinct tails. -/
theorem infinite_negative_residue_matches (r : ℕ) (hr : 0 < r) :
    {μ : YoungDiagram | subdiagramCount μ ∣ tailBase μ + r}.Infinite :=
  (infinite_negative_residue_matches_period_modEq r hr 1 (by decide)).mono fun _ h => h.2

private theorem tailMatches_iff_dvd_add_firstRowSum (μ : YoungDiagram) (n : ℕ) :
    tailMatches μ n ↔ subdiagramCount μ ∣ n + firstRowSum μ := by
  have hh := subdiagramCount_prependRow_add_firstRowSum μ (tailWidth_le μ)
  change tailBase μ + firstRowSum μ = _ at hh
  have hm : (tailBase μ + firstRowSum μ) ≡ 0 [MOD subdiagramCount μ] := by
    rw [Nat.modEq_zero_iff_dvd, hh]
    exact dvd_mul_left _ _
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (((show tailBase μ ≡ n [MOD subdiagramCount μ] from h).add_right _).symm.trans hm)
  · intro h
    exact Nat.ModEq.add_right_cancel' _ (hm.trans (Nat.modEq_zero_iff_dvd.mpr h).symm)

private def oneColumn (h : ℕ) : YoungDiagram := (fromRows [h]).transpose

private theorem oneColumn_width_le (h : ℕ) : (oneColumn h).rowLen 0 ≤ 1 := by
  apply Nat.le_of_not_gt
  intro hw
  have hp : (0, 1) ∈ oneColumn h := YoungDiagram.mem_iff_lt_rowLen.mpr hw
  have ht : (1, 0) ∈ fromRows [h] := YoungDiagram.mem_transpose.mp hp
  have he := rowIndex_lt_length ht
  simp at he

private theorem oneColumn_count (h : ℕ) : subdiagramCount (oneColumn h) = h + 1 := by
  simp [oneColumn, subdiagramCount_fromRows_cons, countRows]

private theorem cap_oneColumn_at_zero (h : ℕ) : capWidth 0 (oneColumn h) = ⊥ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp

/-- A hook with first row of length `w` and `h` additional rows of length one. -/
def hookDiagram (w h : ℕ) (hw : 1 ≤ w) : YoungDiagram :=
  prependRow w (oneColumn h) ((oneColumn_width_le h).trans hw)

private theorem hookDiagram_moments (w h : ℕ) (hw : 1 ≤ w) :
    subdiagramCount (hookDiagram w h hw) = 1 + w * (h + 1) ∧
    2 * firstRowSum (hookDiagram w h hw) = (h + 1) * w * (w + 1) := by
  have hcap (k : ℕ) : subdiagramCount (capWidth (k + 1) (oneColumn h)) = h + 1 := by
    rw [capWidth_eq_self ((oneColumn_width_le h).trans (Nat.succ_le_succ (Nat.zero_le _))),
      oneColumn_count]
  unfold hookDiagram
  rw [subdiagramCount_prependRow_sum, firstRowSum_prependRow]
  clear hw
  induction w with
  | zero => simp [cap_oneColumn_at_zero]
  | succ w ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    constructor
    · rw [show w.succ + 1 = (w + 1) + 1 by omega, Finset.sum_range_succ, hcap, ih₁]
      ring
    · rw [show w.succ + 1 = (w + 1) + 1 by omega, Finset.sum_range_succ, hcap, mul_add, ih₂]
      ring

section FinitePrimeChanges

/-- For a nonnegative residue, the matching tails can all be chosen with periods congruent to
one modulo a prescribed positive integer. -/
theorem infinite_nonnegative_residue_matches_period_one (n P : ℕ) (hP : 0 < P) :
    {μ : YoungDiagram | subdiagramCount μ ≡ 1 [MOD P] ∧ tailMatches μ n}.Infinite := by
  let s : Set YoungDiagram := {μ | subdiagramCount μ ≡ 1 [MOD P] ∧ tailMatches μ n}
  intro hf
  obtain ⟨B, hB⟩ := (hf.image subdiagramCount).bddAbove
  let H := (B + 1) * P
  have hH : B + 1 ≤ H := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (B + 1) hP
  cases n with
  | zero =>
    let w := 2 * H
    have hw : 1 ≤ w := by dsimp [w]; omega
    let μ := hookDiagram w 0 hw
    obtain ⟨hc, hs⟩ := hookDiagram_moments w 0 hw
    have hc' : subdiagramCount μ = 1 + 2 * H := by
      change subdiagramCount (hookDiagram w 0 hw) = _
      simpa [w] using hc
    have h2 : 2 * firstRowSum μ = 2 * (subdiagramCount μ * H) := by
      change 2 * firstRowSum (hookDiagram w 0 hw) = _
      rw [hs, hc']
      dsimp only [w]
      ring
    have hcop : subdiagramCount μ ≡ 1 [MOD P] := by
      rw [hc', add_comm 1, show 2 * H = (2 * (B + 1)) * P by dsimp [H]; ring]
      exact (Nat.modEq_mul_modulus_add_iff.mpr (Nat.ModEq.refl 1)).symm
    have hh : μ ∈ s := by
      refine ⟨hcop, (tailMatches_iff_dvd_add_firstRowSum _ _).mpr ?_⟩
      exact ⟨H, by simp only [zero_add]; omega⟩
    have hle := hB (Set.mem_image_of_mem subdiagramCount hh)
    change subdiagramCount μ ≤ B at hle
    omega
  | succ n =>
    let w := 2 * n + 1
    have hw : 1 ≤ w := by dsimp [w]; omega
    let h := H - 1
    have hhH : h + 1 = H := by dsimp [h]; omega
    let μ := hookDiagram w h hw
    obtain ⟨hc, hs⟩ := hookDiagram_moments w h hw
    have hc' : subdiagramCount μ = 1 + w * H := hc.trans (by rw [hhH])
    have hq : w + 1 = 2 * (n + 1) := by dsimp [w]; omega
    have h2 : 2 * firstRowSum μ = 2 * (w * H * (n + 1)) := by
      change 2 * firstRowSum (hookDiagram w h hw) = _
      rw [hs, hq, hhH]
      ring
    have hsum : n + 1 + firstRowSum μ = subdiagramCount μ * (n + 1) := by
      rw [show firstRowSum μ = w * H * (n + 1) by omega, hc']
      ring
    have hcop : subdiagramCount μ ≡ 1 [MOD P] := by
      rw [hc', add_comm 1, show w * H = (w * (B + 1)) * P by dsimp [H]; ring]
      exact (Nat.modEq_mul_modulus_add_iff.mpr (Nat.ModEq.refl 1)).symm
    have hh : μ ∈ s := ⟨hcop, (tailMatches_iff_dvd_add_firstRowSum _ _).mpr ⟨n + 1, hsum⟩⟩
    have hle := hB (Set.mem_image_of_mem subdiagramCount hh)
    change subdiagramCount μ ≤ B at hle
    have hb : H ≤ w * H := by
      simpa only [one_mul] using Nat.mul_le_mul_right H hw
    omega

/-- A profile whose components outside a fixed finite set of primes come from the same
nonnegative integer has infinitely many matching tails. -/
theorem infinite_profile_matches_agree_away_nonnegative (R : ResidueProfile) (n P : ℕ) (hP : 0 < P)
    (h : ∀ m : ℕ, 0 < m → m.Coprime P → R.value m = n % m) :
    {μ | profileMatches R μ}.Infinite := by
  apply (infinite_nonnegative_residue_matches_period_one n P hP).mono
  rintro μ ⟨hc, hm⟩
  have hcop : (subdiagramCount μ).Coprime P :=
    Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hc)
  change tailBase μ % subdiagramCount μ = R.value (subdiagramCount μ)
  rw [h _ (count_pos μ) hcop]
  exact hm

private theorem residue_value_eq_mul_of_coprime {R S : ResidueProfile} {s t : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (h₁ : R.value s = S.value s) (h₂ : R.value t = S.value t) :
    R.value (s * t) = S.value (s * t) := by
  have hm := Nat.mul_pos hs ht
  have hs' : R.value (s * t) ≡ S.value (s * t) [MOD s] :=
    (R.compatible hm hs (dvd_mul_right s t)).trans
      (h₁.trans (S.compatible hm hs (dvd_mul_right s t)).symm)
  have ht' : R.value (s * t) ≡ S.value (s * t) [MOD t] :=
    (R.compatible hm ht (dvd_mul_left t s)).trans
      (h₂.trans (S.compatible hm ht (dvd_mul_left t s)).symm)
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hs', ht'⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (R.value_lt _ hm), Nat.mod_eq_of_lt (S.value_lt _ hm)]
    using h

private theorem period_split_of_modEq {m s P : ℕ} (hm : 0 < m) (hs : 0 < s) (hP : 0 < P)
    (hc : m ≡ s [MOD s * s * P]) :
    ∃ t : ℕ, 0 < t ∧ m = s * t ∧ s.Coprime t ∧ t.Coprime P := by
  let L := s * s * P
  have hsL : s ≤ L := by
    have hh : 1 ≤ s * P := Nat.mul_pos hs hP
    simpa only [L, Nat.mul_assoc, Nat.mul_one] using Nat.mul_le_mul_left s hh
  have hmod' : m % L = s % L := hc
  have hsm : s ≤ m := by
    rcases lt_or_eq_of_le hsL with hl | hl
    · have he : m % L = s := hmod'.trans (Nat.mod_eq_of_lt hl)
      exact he ▸ Nat.mod_le m L
    · have he : s % L = 0 := by rw [hl, Nat.mod_self]
      exact hl.le.trans (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero (hmod'.trans he)))
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hsm).mp hc.symm
  let t := 1 + s * P * k
  have ht : 0 < t := by dsimp [t]; omega
  have hmt : m = s * t := by
    calc
      m = s + s * s * P * k := by omega
      _ = s * t := by dsimp [t]; ring
  have hmod : t ≡ 1 [MOD s * P] := by
    dsimp [t]
    exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have hcop : t.Coprime (s * P) :=
    Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hmod)
  exact ⟨t, ht, hmt, (hcop.coprime_dvd_right (dvd_mul_right s P)).symm,
    hcop.coprime_dvd_right (dvd_mul_left P s)⟩

/-- For a negative integer, the components at any finite set of primes can change while
retaining infinitely many matches, provided the profile still agrees at the seed period. -/
theorem infinite_profile_matches_agree_away_negative (R : ResidueProfile) (r P : ℕ)
    (hr : 0 < r) (hP : 0 < P)
    (hs : R.value (negativeResidueSeedPeriod r) =
      (integerResidueProfile (-(r : ℤ))).value (negativeResidueSeedPeriod r))
    (h : ∀ m : ℕ, 0 < m → m.Coprime P → R.value m = (integerResidueProfile (-(r : ℤ))).value m) :
    {μ | profileMatches R μ}.Infinite := by
  let s := negativeResidueSeedPeriod r
  have hpos : 0 < s := negativeResidueSeedPeriod_pos r
  apply (infinite_negative_residue_matches_period_modEq r hr (s * s * P)
    (Nat.mul_pos (Nat.mul_pos hpos hpos) hP)).mono
  rintro μ ⟨hc, hd⟩
  obtain ⟨t, ht, he, hst, htP⟩ := period_split_of_modEq (count_pos μ) hpos hP hc
  have coord : R.value (subdiagramCount μ) = (integerResidueProfile (-(r : ℤ))).value (subdiagramCount μ) := by
    rw [he]
    exact residue_value_eq_mul_of_coprime hpos ht hst hs (h _ ht htP)
  have hmatch : profileMatches (integerResidueProfile (-(r : ℤ))) μ := by
    rw [profileMatches_integer_iff, Int.modEq_iff_dvd,
      show -(r : ℤ) - (tailBase μ : ℤ) = -((tailBase μ : ℤ) + r) by ring,
      Int.dvd_neg, ← Int.natCast_add, Int.natCast_dvd_natCast]
    exact hd
  change tailBase μ % subdiagramCount μ = R.value (subdiagramCount μ)
  rw [coord]
  exact hmatch

/-- An integer has infinitely many matching tails with periods prime to six. -/
theorem infinite_integer_profile_matches_prime_to_six (z : ℤ) :
    {μ | (subdiagramCount μ).Coprime 6 ∧ profileMatches (integerResidueProfile z) μ}.Infinite := by
  by_cases hz : 0 ≤ z
  · apply (infinite_nonnegative_residue_matches_period_one z.toNat 6 (by decide)).mono
    rintro μ ⟨hc, hm⟩
    refine ⟨Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hc), ?_⟩
    rw [profileMatches_integer_iff, ← Int.toNat_of_nonneg hz, Int.natCast_modEq_iff]
    exact hm
  · let r := (-z).toNat
    have hr : 0 < r := by dsimp [r]; omega
    have hz' : z = -(r : ℤ) := by dsimp [r]; omega
    apply (infinite_negative_residue_matches_period_modEq r hr 6 (by decide)).mono
    rintro μ ⟨hc, hd⟩
    have hc' := hc.trans (negativeResidueSeedPeriod_mod_six r)
    refine ⟨Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hc'), ?_⟩
    rw [profileMatches_integer_iff, hz', Int.modEq_iff_dvd,
      show -(r : ℤ) - (tailBase μ : ℤ) = -((tailBase μ : ℤ) + r) by ring,
      Int.dvd_neg, ← Int.natCast_add, Int.natCast_dvd_natCast]
    exact hd

/-- The components at two and three may be arbitrary when the profile elsewhere comes from
one integer. -/
theorem infinite_profile_matches_agree_away_six (R : ResidueProfile) (z : ℤ)
    (h : ∀ m : ℕ, 0 < m → m.Coprime 6 → R.value m = (integerResidueProfile z).value m) :
    {μ | profileMatches R μ}.Infinite := by
  apply (infinite_integer_profile_matches_prime_to_six z).mono
  rintro μ ⟨hc, hm⟩
  change tailBase μ % subdiagramCount μ = R.value (subdiagramCount μ)
  rw [h _ (count_pos μ) hc]
  exact hm

open Filter

/-- Control of the residues prime to six suffices for fiber growth along the sequence. -/
theorem tendsto_fiber_along_residues_away_six {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (z : ℤ) (hg : Tendsto f l atTop)
    (hr : ∀ m : ℕ, 0 < m → m.Coprime 6 → ∀ᶠ i in l, f i % m = (integerResidueProfile z).value m) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  apply tendsto_fiber_of_eventual_tail_matches (infinite_integer_profile_matches_prime_to_six z) hg
  rintro μ ⟨hc, hm⟩
  exact (hr _ (count_pos μ) hc).mono fun _ h => hm.trans h.symm

/-- An explicit sequence with different limits at the primes over six and away from them. -/
theorem tendsto_fiber_along_six_pow_factorial_sub_two :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = 6 ^ j.factorial - 2})
      atTop atTop := by
  apply tendsto_fiber_along_residues_away_six (-1)
  · refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with j hj
    have hpow : j.factorial < 6 ^ j.factorial := Nat.lt_pow_self (by decide)
    exact Nat.le_sub_of_add_le (hj.trans (Nat.self_le_factorial j |>.trans hpow.le))
  · intro m hm hcop
    have heuler := Nat.ModEq.pow_totient hcop.symm
    filter_upwards [eventually_ge_atTop m.totient] with j hj
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr hm) hj
    have hpow : 6 ^ j.factorial ≡ 1 [MOD m] := by
      rw [hk, pow_mul]
      simpa only [one_pow] using heuler.pow k
    have htwo : 2 ≤ 6 ^ j.factorial := by
      have he := Nat.pow_le_pow_right (show 0 < (6 : ℕ) by decide) (show 1 ≤ j.factorial from Nat.factorial_pos j)
      simpa only [pow_one] using (show 2 ≤ 6 by decide).trans he
    have hh := (Int.natCast_modEq_iff.mpr hpow).sub_right 2
    change (6 ^ j.factorial - 2) % m = ((-1 : ℤ) % (m : ℤ)).toNat
    rw [← Int.ofNat_inj, Int.natCast_mod, Int.natCast_sub htwo,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))]
    exact hh

end FinitePrimeChanges

/-- Every fixed nonnegative integer is matched by infinitely many distinct hooks. -/
theorem infinite_nonnegative_residue_matches (n : ℕ) :
    {μ : YoungDiagram | tailMatches μ n}.Infinite :=
  (infinite_nonnegative_residue_matches_period_one n 1 (by decide)).mono fun _ h => h.2

/-- Every profile arising from an ordinary integer has infinitely many matching tails. -/
theorem infinite_integer_profile_matches (z : ℤ) :
    {μ | profileMatches (integerResidueProfile z) μ}.Infinite :=
  (infinite_integer_profile_matches_prime_to_six z).mono fun _ h => h.2

/-- In particular, the fibers grow along every sequence tending to infinity whose residue
modulo each positive integer is eventually that of the fixed integer `z`. -/
theorem tendsto_fiber_along_integer_profile {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (z : ℤ) (hg : Filter.Tendsto f l Filter.atTop)
    (hr : ∀ m : ℕ, 0 < m → ∀ᶠ i in l, f i % m = (integerResidueProfile z).value m) :
    Filter.Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l Filter.atTop :=
  tendsto_fiber_along_profile _ (infinite_integer_profile_matches z) hg hr

end IntegralResidues

section HookPeriods

private theorem exists_hook_with_period {m w : ℕ} (hm : 1 < m) (hw : 1 ≤ w)
    (hd : w ∣ m - 1) : ∃ h, subdiagramCount (hookDiagram w h hw) = m := by
  obtain ⟨a, ha⟩ := hd
  have ha' : 0 < a := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at ha
    omega
  refine ⟨a - 1, ?_⟩
  rw [(hookDiagram_moments w _ hw).1, Nat.sub_add_cancel ha']
  omega

private theorem exists_matching_hook_of_integer_period (R : ResidueProfile) {m n : ℕ}
    (hm : 1 < m) (hn : 0 < n) (hd : (2 * n - 1) ∣ m - 1)
    (hr : R.value m = n % m) :
    ∃ μ : YoungDiagram, subdiagramCount μ = m ∧ profileMatches R μ := by
  let w := 2 * n - 1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hw' : w + 1 = 2 * n := by dsimp [w]; omega
  obtain ⟨h, he⟩ := exists_hook_with_period hm hw hd
  let μ := hookDiagram w h hw
  obtain ⟨hC, hS⟩ := hookDiagram_moments w h hw
  have h2 : 2 * firstRowSum μ = 2 * (w * (h + 1) * n) := by
    change 2 * firstRowSum (hookDiagram w h hw) = _
    rw [hS, hw']
    ring
  have hsum : n + firstRowSum μ = subdiagramCount μ * n := by
    rw [show firstRowSum μ = w * (h + 1) * n by omega]
    change _ = subdiagramCount (hookDiagram w h hw) * n
    rw [hC]
    ring
  have ht : tailMatches μ n := (tailMatches_iff_dvd_add_firstRowSum μ n).mpr ⟨n, hsum⟩
  have he' : subdiagramCount μ = m := he
  refine ⟨μ, he', ?_⟩
  change tailBase μ % subdiagramCount μ = n % subdiagramCount μ at ht
  unfold profileMatches
  rw [he', hr]
  rwa [he'] at ht

private theorem exists_matching_hook_of_odd_period (R : ResidueProfile) {m w : ℕ}
    (hm : 1 < m) (hcop : m.Coprime 2) (hw : 1 ≤ w) (hd : w ∣ m - 1)
    (hr : 2 * R.value m ≡ w + 1 [MOD m]) :
    ∃ μ : YoungDiagram, subdiagramCount μ = m ∧ profileMatches R μ := by
  obtain ⟨h, he⟩ := exists_hook_with_period hm hw hd
  let μ := hookDiagram w h hw
  have he' : subdiagramCount μ = m := he
  obtain ⟨hC, hS⟩ := hookDiagram_moments w h hw
  have hsum : w + 1 + 2 * firstRowSum μ = m * (w + 1) := by
    rw [← he']
    change w + 1 + 2 * firstRowSum (hookDiagram w h hw) =
      subdiagramCount (hookDiagram w h hw) * (w + 1)
    rw [hC, hS]
    ring
  have hmod : 2 * R.value m + 2 * firstRowSum μ ≡ 0 [MOD m] := by
    apply (hr.add_right _).trans
    rw [hsum]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hdiv : m ∣ 2 * (R.value m + firstRowSum μ) := by
    rw [mul_add]
    exact Nat.modEq_zero_iff_dvd.mp hmod
  have htail : tailMatches μ (R.value m) :=
    (tailMatches_iff_dvd_add_firstRowSum μ (R.value m)).mpr (he'.symm ▸ hcop.dvd_of_dvd_mul_left hdiv)
  refine ⟨μ, he', ?_⟩
  change tailBase μ % subdiagramCount μ = R.value m % subdiagramCount μ at htail
  unfold profileMatches
  rw [he'] at htail ⊢
  exact htail.trans (Nat.mod_eq_of_lt (R.value_lt m (by omega)))

/-- The profile has infinitely many matching hooks if it meets the hook condition at
arbitrarily large odd periods. -/
theorem infinite_profile_matches_of_hook_periods (R : ResidueProfile)
    (h : ∀ B : ℕ, ∃ m w : ℕ, B < m ∧ 1 < m ∧ m.Coprime 2 ∧ 1 ≤ w ∧ w ∣ m - 1 ∧
      2 * R.value m ≡ w + 1 [MOD m]) :
    {μ | profileMatches R μ}.Infinite := by
  intro hf
  obtain ⟨B, hB⟩ := (hf.image subdiagramCount).bddAbove
  obtain ⟨m, w, hlt, hm, hcop, hw, hd, hr⟩ := h B
  obtain ⟨μ, he, hμ⟩ := exists_matching_hook_of_odd_period R hm hcop hw hd hr
  exact (not_le_of_gt hlt) (he ▸ hB (Set.mem_image_of_mem subdiagramCount hμ))

/-- Residue zero or one at arbitrarily large odd moduli suffices, with no restrictions
on the other moduli. -/
theorem infinite_profile_matches_of_unbounded_zero_one (R : ResidueProfile)
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime 2 ∧ R.value m ≤ 1) :
    {μ | profileMatches R μ}.Infinite := by
  apply infinite_profile_matches_of_hook_periods R
  intro B
  obtain ⟨m, hm, hc, hv⟩ := h (max B 1)
  have hB : B < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm1 : 1 < m := lt_of_le_of_lt (le_max_right _ _) hm
  by_cases hz : R.value m = 0
  · refine ⟨m, m - 1, hB, hm1, hc, by omega, dvd_rfl, ?_⟩
    rw [hz, Nat.mul_zero, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    simp [Nat.ModEq]
  · have hone : R.value m = 1 := by omega
    exact ⟨m, 1, hB, hm1, hc, le_rfl, one_dvd _, by rw [hone]⟩

end HookPeriods

section UnboundedAgreement

/-- A chosen residue agrees with the fraction `z / a` after clearing the denominator. -/
def ResidueProfile.agreesAt (R : ResidueProfile) (a : ℕ) (z : ℤ) (m : ℕ) : Prop :=
  (a : ℤ) * (R.value m : ℤ) ≡ z [ZMOD (m : ℤ)]

private theorem profile_value_modEq_of_dvd (R : ResidueProfile) {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m) :
    R.value m ≡ R.value d [MOD d] :=
  (R.compatible hm hd hdiv).trans (Nat.mod_eq_of_lt (R.value_lt _ hd)).symm

private theorem profile_agreesAt_of_dvd (R : ResidueProfile) {a m d : ℕ} {z : ℤ}
    (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m) (he : R.agreesAt a z m) : R.agreesAt a z d := by
  have hr := (Int.natCast_modEq_iff.mpr (profile_value_modEq_of_dvd R hm hd hdiv)).mul_left (a : ℤ)
  exact hr.symm.trans (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdiv) he)

private theorem profile_agreesAt_lcm (R : ResidueProfile) {a m k : ℕ} {z : ℤ}
    (hm : 0 < m) (hk : 0 < k) (h₁ : R.agreesAt a z m) (h₂ : R.agreesAt a z k) :
    R.agreesAt a z (m.lcm k) := by
  have hpos := Nat.lcm_pos hm hk
  have hm' := Int.natCast_modEq_iff.mpr (profile_value_modEq_of_dvd R hpos hm (Nat.dvd_lcm_left m k))
  have hk' := Int.natCast_modEq_iff.mpr (profile_value_modEq_of_dvd R hpos hk (Nat.dvd_lcm_right m k))
  exact Int.modEq_and_modEq_iff_modEq_lcm.mp ⟨(hm'.mul_left (a : ℤ)).trans h₁,
    (hk'.mul_left (a : ℤ)).trans h₂⟩

private theorem unbounded_divisor_family_period_one (D : Set ℕ) (w B : ℕ)
    (hw : 0 < w) (h1 : 1 ∈ D)
    (hlcm : ∀ {a b : ℕ}, a ∈ D → b ∈ D → a.lcm b ∈ D)
    (hdvd : ∀ {a b : ℕ}, a ∣ b → b ∈ D → a ∈ D)
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime w ∧ m ∈ D) :
    ∃ d : ℕ, B < d ∧ 1 < d ∧ d ≡ 1 [MOD w] ∧ d ∈ D := by
  choose next hnext using h
  let M : ℕ → ℕ := Nat.rec 1 fun _ m => m.lcm (next ((B + 2) * m))
  have hM (i : ℕ) : 0 < M i ∧ (M i).Coprime w ∧ M i ∈ D := by
    induction i with
    | zero => exact ⟨Nat.zero_lt_one,Nat.coprime_one_left _,h1⟩
    | succ i ih =>
      let x := M i
      let y := next ((B + 2) * x)
      have hy : 0 < y := (Nat.zero_le _).trans_lt (hnext _).1
      have hc : (x * y).Coprime w := Nat.coprime_mul_iff_left.mpr ⟨ih.2.1, (hnext _).2.1⟩
      exact ⟨Nat.lcm_pos ih.1 hy, hc.coprime_dvd_left (Nat.lcm_dvd_mul _ _),
        hlcm ih.2.2 (hnext _).2.2⟩
  have hstep (i : ℕ) : (B + 2) * M i < M (i + 1) :=
    (hnext _).1.trans_le (Nat.le_of_dvd (hM (i+1)).1 (Nat.dvd_lcm_right _ _))
  have hmono : StrictMono M := by
    apply strictMono_nat_of_lt_succ
    intro i
    have hl : M i ≤ (B + 2) * M i := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (M i) (show 1 ≤ B + 2 by omega)
    exact hl.trans_lt (hstep i)
  have hchain {i j : ℕ} (hij : i ≤ j) : M i ∣ M j := by
    induction j, hij using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j hj ih => exact ih.trans (Nat.dvd_lcm_left _ _)
  obtain ⟨i,j,hij,heq⟩ := (Set.finite_lt_nat w).exists_lt_map_eq_of_forall_mem
    (f := fun i => M i % w) (fun _ => Nat.mod_lt _ hw)
  obtain ⟨d,hd⟩ := hchain hij.le
  have hlarge : B + 2 < d := by
    have hlt := (hstep i).trans_le (hmono.monotone (Nat.succ_le_of_lt hij))
    rw [hd, mul_comm (B + 2)] at hlt
    exact (mul_lt_mul_iff_right₀ (hM i).1).mp hlt
  have hone : d ≡ 1 [MOD w] := by
    apply Nat.ModEq.cancel_left_of_coprime (hM i).2.1.symm
    rw [← hd, Nat.mul_one]
    exact heq.symm
  exact ⟨d,by omega,by omega,hone,hdvd (hd ▸ dvd_mul_left d (M i)) (hM j).2.2⟩

private theorem profile_unbounded_agreesAt_period_one (R : ResidueProfile) (a w B : ℕ) (z : ℤ)
    (hw : 0 < w)
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime w ∧ R.agreesAt a z m) :
    ∃ d : ℕ, B < d ∧ 1 < d ∧ d ≡ 1 [MOD w] ∧ R.agreesAt a z d := by
  let D : Set ℕ := {m | 0 < m ∧ R.agreesAt a z m}
  have h1 : 1 ∈ D := ⟨Nat.zero_lt_one,Int.modEq_one⟩
  have hlcm {m n : ℕ} (hm : m ∈ D) (hn : n ∈ D) : m.lcm n ∈ D :=
    ⟨Nat.lcm_pos hm.1 hn.1, profile_agreesAt_lcm R hm.1 hn.1 hm.2 hn.2⟩
  have hdvd {m n : ℕ} (hd : m ∣ n) (hn : n ∈ D) : m ∈ D :=
    let hm := Nat.pos_of_dvd_of_pos hd hn.1
    ⟨hm, profile_agreesAt_of_dvd R hn.1 hm hd hn.2⟩
  obtain ⟨d,hBd,hd,hone,hm⟩ := unbounded_divisor_family_period_one D w B hw h1 hlcm hdvd
    (fun B => let ⟨m,hBm,hcop,hm⟩ := h B; ⟨m,hBm,hcop,Nat.zero_lt_of_lt hBm,hm⟩)
  exact ⟨d,hBd,hd,hone,hm.2⟩

private theorem profile_unbounded_agreement_period_one (R : ResidueProfile) (a z w B : ℕ)
    (hw : 0 < w)
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime w ∧ a * R.value m ≡ z [MOD m]) :
    ∃ d : ℕ, B < d ∧ 1 < d ∧ d ≡ 1 [MOD w] ∧ a * R.value d ≡ z [MOD d] := by
  have lift (B : ℕ) : ∃ m : ℕ, B < m ∧ m.Coprime w ∧ R.agreesAt a (z : ℤ) m := by
    obtain ⟨m, hm, hc, he⟩ := h B
    exact ⟨m, hm, hc, by simpa only [ResidueProfile.agreesAt, Int.natCast_mul] using Int.natCast_modEq_iff.mpr he⟩
  obtain ⟨d, hd, hp, hclass, ha⟩ := profile_unbounded_agreesAt_period_one R a w B (z : ℤ) hw lift
  refine ⟨d, hd, hp, hclass, Int.natCast_modEq_iff.mp ?_⟩
  simpa only [ResidueProfile.agreesAt, Int.natCast_mul] using ha

/-- Agreement with a positive integer at arbitrarily large moduli prime to twice that
integer minus one suffices for infinitely many matching tails. -/
theorem infinite_profile_matches_of_unbounded_positive_agreement (R : ResidueProfile) (n : ℕ)
    (hn : 0 < n) (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime (2 * n - 1) ∧
      R.value m = n % m) :
    {μ | profileMatches R μ}.Infinite := by
  intro hf
  obtain ⟨B, hB⟩ := (hf.image subdiagramCount).bddAbove
  let w := 2 * n - 1
  have hw : 0 < w := by dsimp [w]; omega
  have h' (B : ℕ) : ∃ m : ℕ, B < m ∧ m.Coprime w ∧ 1 * R.value m ≡ n [MOD m] := by
    obtain ⟨m, hm, hc, hr⟩ := h B
    refine ⟨m, hm, hc, ?_⟩
    simp [hr, Nat.ModEq]
  obtain ⟨m, hB', hm, hmod, hr⟩ := profile_unbounded_agreement_period_one R 1 n w B hw h'
  have hdiv : w ∣ m - 1 := (Nat.modEq_iff_dvd' hm.le).mp hmod.symm
  have heq : R.value m = n % m := by
    simpa only [Nat.ModEq, Nat.one_mul, Nat.mod_eq_of_lt (R.value_lt m (Nat.zero_lt_one.trans hm))]
      using hr
  obtain ⟨μ, he, ht⟩ := exists_matching_hook_of_integer_period R hm hn hdiv heq
  exact (not_le_of_gt hB') (he ▸ hB (Set.mem_image_of_mem subdiagramCount ht))

/-- A half-integer at least one suffices when it agrees at arbitrarily large moduli
prime to twice its numerator minus two. -/
theorem infinite_profile_matches_of_unbounded_half_integer_agreement (R : ResidueProfile) (j : ℕ)
    (hj : 2 ≤ j) (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime (2 * (j - 1)) ∧
      2 * R.value m ≡ j [MOD m]) :
    {μ | profileMatches R μ}.Infinite := by
  apply infinite_profile_matches_of_hook_periods R
  intro B
  let w := j - 1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hw' : w + 1 = j := by dsimp [w]; omega
  obtain ⟨m, hB, hm, hc, hr⟩ := profile_unbounded_agreement_period_one R 2 j (2 * w) B
    (Nat.mul_pos (by decide) hw) h
  have hmod2 : m ≡ 1 [MOD 2] := hc.of_dvd (dvd_mul_right 2 w)
  have hcop : m.Coprime 2 := Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hmod2)
  have hdiv : w ∣ m - 1 := (Nat.modEq_iff_dvd' hm.le).mp (hc.of_dvd (dvd_mul_left w 2)).symm
  refine ⟨m, w, hB, hm, hcop, hw, hdiv, ?_⟩
  rwa [hw']

/-- A positive integral component at one prime yields infinitely many matching hooks
when that prime is coprime to twice that integer minus one. -/
theorem infinite_profile_matches_local_integer (R : ResidueProfile) (p n : ℕ)
    (hp : 1 < p) (hn : 0 < n) (hc : p.Coprime (2 * n - 1))
    (hR : ∀ e : ℕ, R.value (p ^ e) = n % (p ^ e)) :
    {μ | profileMatches R μ}.Infinite := by
  apply infinite_profile_matches_of_unbounded_positive_agreement R n hn
  intro B
  exact ⟨p ^ B, Nat.lt_pow_self hp, hc.pow_left _, hR B⟩

/-- At an odd prime a half-integral component at least one suffices when the prime is
coprime to twice the component minus one. -/
theorem infinite_profile_matches_local_half_integer (R : ResidueProfile) (p j : ℕ)
    (hp : 1 < p) (hodd : p % 2 = 1) (hj : 2 ≤ j) (hc : p.Coprime (j - 1))
    (hR : ∀ e : ℕ, 2 * R.value (p ^ e) ≡ j [MOD p ^ e]) :
    {μ | profileMatches R μ}.Infinite := by
  apply infinite_profile_matches_of_unbounded_half_integer_agreement R j hj
  intro B
  have hop : p ≡ 1 [MOD 2] := by simpa only [Nat.ModEq] using hodd
  have hp2 : p.Coprime 2 := Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hop)
  have hp' : p.Coprime (2 * (j - 1)) := Nat.coprime_mul_iff_right.mpr ⟨hp2, hc⟩
  exact ⟨p ^ B, Nat.lt_pow_self hp, hp'.pow_left _, hR B⟩

/-- Bounded residues on infinitely many primes force infinitely many matching tails. -/
theorem infinite_profile_matches_of_bounded_prime_residues (R : ResidueProfile) (K : ℕ)
    (h : {p : ℕ | p.Prime ∧ R.value p ≤ K}.Infinite) :
    {μ | profileMatches R μ}.Infinite := by
  let s (z : ℕ) : Set ℕ := {p : ℕ | p.Prime ∧ R.value p = z}
  have hs : ∃ z ≤ K, (s z).Infinite := by
    by_contra! hh
    apply h
    refine ((Finset.range (K + 1)).finite_toSet.biUnion
      (fun z hz => hh z (Nat.le_of_lt_succ (Finset.mem_range.mp hz)))).subset ?_
    intro p hp
    exact Set.mem_iUnion₂.mpr ⟨R.value p, Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2), hp.1, rfl⟩
  obtain ⟨z, _, hz⟩ := hs
  cases z with
  | zero =>
    apply infinite_profile_matches_of_unbounded_zero_one R
    intro B
    obtain ⟨p, hp, hlt⟩ := hz.exists_gt (max B 2)
    have htwo : 2 < p := (le_max_right B 2).trans_lt hlt
    refine ⟨p, (le_max_left B 2).trans_lt hlt, ?_, ?_⟩
    · apply hp.1.coprime_iff_not_dvd.mpr
      exact fun hd => (not_le_of_gt htwo) (Nat.le_of_dvd (by decide) hd)
    · exact hp.2.le.trans (by decide)
  | succ z =>
    apply infinite_profile_matches_of_unbounded_positive_agreement R (z + 1) (Nat.succ_pos z)
    intro B
    let w := 2 * (z + 1) - 1
    obtain ⟨p, hp, hpw⟩ := hz.exists_gt (max B w)
    have hw : 0 < w := by dsimp [w]; omega
    have hwp : w < p := (le_max_right _ _).trans_lt hpw
    have hzp : z + 1 < p := (show z + 1 ≤ w by dsimp [w]; omega).trans_lt hwp
    refine ⟨p, (le_max_left _ _).trans_lt hpw, ?_, ?_⟩
    · apply hp.1.coprime_iff_not_dvd.mpr
      exact fun hd => (not_le_of_gt hwp) (Nat.le_of_dvd hw hd)
    · exact hp.2.trans (Nat.mod_eq_of_lt hzp).symm

end UnboundedAgreement

section HalfIntegerProfiles

open Filter

private theorem tailMatches_of_scaled_modEq {d n : ℕ} {z : ℤ} {μ : YoungDiagram}
    (hcop : (subdiagramCount μ).Coprime d)
    (h₁ : (d : ℤ) * (tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)])
    (h₂ : (d : ℤ) * (n : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)]) : tailMatches μ n := by
  have h := h₁.trans h₂.symm
  rw [← Int.natCast_mul, ← Int.natCast_mul, Int.natCast_modEq_iff] at h
  exact Nat.ModEq.cancel_left_of_coprime hcop h

private theorem profileMatches_of_scaled_modEq (R : ResidueProfile) {d : ℕ} {z : ℤ} {μ : YoungDiagram}
    (hcop : (subdiagramCount μ).Coprime d)
    (h₁ : (d : ℤ) * (tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)])
    (h₂ : (d : ℤ) * (R.value (subdiagramCount μ) : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)]) :
    profileMatches R μ := by
  have h := tailMatches_of_scaled_modEq hcop h₁ h₂
  unfold tailMatches Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt (R.value_lt _ (count_pos μ))] at h

/-- If a profile takes the value `z / 2` at every odd modulus, it matches infinitely
many tails. This includes both signs and permits an arbitrary component at two. -/
theorem infinite_profile_matches_agree_with_half_integer (R : ResidueProfile) (z : ℤ)
    (h : ∀ m : ℕ, 0 < m → m.Coprime 2 → 2 * (R.value m : ℤ) ≡ z [ZMOD (m : ℤ)]) :
    {μ | profileMatches R μ}.Infinite := by
  by_cases hz : 2 ∣ z
  · obtain ⟨t, rfl⟩ := hz
    apply (infinite_integer_profile_matches_prime_to_six t).mono
    rintro μ ⟨hc, hm⟩
    have hcop := hc.coprime_dvd_right (show 2 ∣ 6 by decide)
    apply profileMatches_of_scaled_modEq R hcop
      ((profileMatches_integer_iff _ _).mp hm |>.mul_left 2)
    exact h _ (count_pos μ) hcop
  by_cases hone : z = 1
  · subst z
    apply infinite_positive_half_residue_matches.mono
    rintro μ ⟨hc, hm⟩
    exact profileMatches_of_scaled_modEq R hc hm (h _ (count_pos μ) hc)
  by_cases hneg : z < 0
  · let r := (-z).toNat
    have he : z = -(r : ℤ) := by dsimp [r]; omega
    have hodd : r % 2 = 1 := by
      by_contra hn
      apply hz
      have hr : r % 2 = 0 := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hr
      refine ⟨-(k : ℤ), ?_⟩
      rw [he, hk]
      push_cast
      ring
    apply (infinite_negative_half_residue_matches r hodd).mono
    rintro μ ⟨hc, hm⟩
    exact profileMatches_of_scaled_modEq R hc hm (he ▸ h _ (count_pos μ) hc)
  have hz0 : z ≠ 0 := fun hz0 => hz (hz0 ▸ dvd_zero _)
  let j := z.toNat
  have hcast : (j : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hj : 2 ≤ j := by omega
  apply infinite_profile_matches_of_unbounded_half_integer_agreement R j hj
  intro B
  let w := 2 * (j - 1)
  have hw : 0 < w := Nat.mul_pos (by decide) (by omega)
  let m := (B + 1) * w + 1
  have hm : B < m := by
    have hb : (B + 1) * 1 ≤ (B + 1) * w := Nat.mul_le_mul_left _ hw
    dsimp [m]
    omega
  have hmod : m ≡ 1 [MOD w] := by simp [m, Nat.ModEq]
  have hc : m.Coprime w := Nat.coprime_of_mul_modEq_one 1
    (by simpa only [Nat.mul_one] using hmod)
  have hcop := hc.coprime_dvd_right (dvd_mul_right 2 (j - 1))
  have hval := h m (Nat.zero_le B |>.trans_lt hm) hcop
  refine ⟨m, hm, hc, Int.natCast_modEq_iff.mp ?_⟩
  simpa only [Nat.cast_ofNat, Int.natCast_mul, hcast] using hval

/-- The multiplicities diverge along powers of two whose exponents are one less than factorials. -/
theorem tendsto_fiber_along_two_pow_factorial_pred :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2 ^ (j.factorial - 1)})
      atTop atTop := by
  apply tendsto_fiber_of_eventual_tail_matches infinite_positive_half_residue_matches
  · refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with j hj
    have hle := Nat.self_le_factorial j
    exact (show k ≤ j.factorial - 1 by omega).trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  · rintro μ ⟨hc, hμ⟩
    let m := subdiagramCount μ
    have heuler := Nat.ModEq.pow_totient hc.symm
    filter_upwards [eventually_ge_atTop m.totient] with j hj
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr (count_pos μ)) hj
    have hp : 2 ^ j.factorial ≡ 1 [MOD m] := by
      rw [hk, pow_mul]
      simpa only [one_pow] using heuler.pow k
    apply tailMatches_of_scaled_modEq hc hμ
    rw [← Int.natCast_mul]
    apply Int.natCast_modEq_iff.mpr
    rw [← pow_succ', Nat.sub_add_cancel (Nat.factorial_pos j)]
    exact hp

end HalfIntegerProfiles

section ThreeRowObstruction

private theorem three_rows_residue {a b : ℕ} (hab : b ≤ a) :
    let q : ℤ := 2 * (b : ℤ) + 1
    let μ := fromRows [a,b,1]
    96 * q * (tailBase μ : ℤ) ≡ (q ^ 2 - 1) * (q ^ 2 + 3) [ZMOD (subdiagramCount μ : ℤ)] := by
  dsimp only
  let q : ℤ := 2 * (b : ℤ) + 1
  let μ := fromRows [a,b,1]
  change 96 * q * (tailBase μ : ℤ) ≡ (q ^ 2 - 1) * (q ^ 2 + 3) [ZMOD (subdiagramCount μ : ℤ)]
  have hC : (subdiagramCount μ : ℤ) + (b : ℤ) * (b + 1) =
      ((a : ℤ) + 1) * (2 * (b : ℤ) + 1) := by
    exact_mod_cast (three_rows_moments a b hab).1
  have hS : 6 * (firstRowSum μ : ℤ) + 2 * (b : ℤ) ^ 3 =
      3 * (2 * (b : ℤ) + 1) * (a : ℤ) * ((a : ℤ) + 1) + 2 * (b : ℤ) := by
    exact_mod_cast (three_rows_moments a b hab).2
  have h : (subdiagramCount μ : ℤ) ∣
      (96 * q) * (firstRowSum μ : ℤ) - -((q ^ 2 - 1) * (q ^ 2 + 3)) := by
    refine ⟨48 * ((subdiagramCount μ : ℤ) + 2 * (b : ℤ) * (b + 1) - q), ?_⟩
    dsimp only [q]
    linear_combination 16 * (2 * (b : ℤ) + 1) * hS -
      48 * ((subdiagramCount μ : ℤ) + (b : ℤ) * (b + 1) +
        ((a : ℤ) + 1) * (2 * (b : ℤ) + 1) - (2 * (b : ℤ) + 1)) * hC
  simpa only [neg_neg] using tailBase_scaled_modEq μ h

private theorem three_rows_width_bound {a b : ℕ} (hab : b ≤ a) :
    (b + 1) ^ 2 ≤ subdiagramCount (fromRows [a,b,1]) := by
  have h := (three_rows_moments a b hab).1
  have hm := Nat.mul_le_mul_right (2 * b + 1) (Nat.add_le_add_right hab 1)
  nlinarith only [h, hm]

private theorem exists_missing_three_rows_residue (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ r : ℕ, r < p ∧ ∀ u : ZMod p,
      (96 : ZMod p) * u * (r : ZMod p) ≠ (u ^ 2 - 1) * (u ^ 2 + 3) := by
  let : Fact p.Prime := ⟨hp⟩
  let allowed : Finset (ZMod p) := Finset.univ.erase 0
  let f (u : ZMod p) := (u ^ 2 - 1) * (u ^ 2 + 3) / (96 * u)
  have hcard : (allowed.image f).card < (Finset.univ : Finset (ZMod p)).card := by
    apply Finset.card_image_le.trans_lt
    exact Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ 0))
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hp96 : ¬ p ∣ 96 := by
    rw [show (96 : ℕ) = 2 ^ 5 * 3 by decide, hp.dvd_mul]
    exact fun h => h.elim
      (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h); omega)
      (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have h96 : (96 : ZMod p) ≠ 0 := by
    exact fun h => hp96 ((ZMod.natCast_eq_zero_iff _ _).mp h)
  refine ⟨v.val, ZMod.val_lt v, ?_⟩
  intro u he
  rw [ZMod.natCast_zmod_val] at he
  have hu : u ≠ 0 := by
    intro hz
    rw [hz] at he
    simp at he
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  apply hv
  refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, ?_⟩
  apply (div_eq_iff (mul_ne_zero h96 hu)).mpr
  rw [mul_comm v, he]

/-- At every prime at least five, one residue rules out all tails with rows
`[a,b,1]` whose periods are divisible by that prime. -/
theorem exists_prime_residue_avoiding_three_rows (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ r : ℕ, r < p ∧ ∀ (a b : ℕ), b ≤ a →
      p ∣ subdiagramCount (fromRows [a,b,1]) →
      ¬ tailBase (fromRows [a,b,1]) ≡ r [MOD p] := by
  obtain ⟨r, hr, havoid⟩ := exists_missing_three_rows_residue p hp h5
  refine ⟨r, hr, fun a b hab hdiv hm => ?_⟩
  have hh := (three_rows_residue hab).of_dvd (Int.natCast_dvd_natCast.mpr hdiv)
  rw [← ZMod.intCast_eq_intCast_iff] at hh
  have ht : (tailBase (fromRows [a,b,1]) : ZMod p) = (r : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  apply havoid (2 * (b : ZMod p) + 1)
  push_cast at hh
  rwa [ht] at hh

private noncomputable def threeRowPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m) ×ˢ (Finset.range m.sqrt)).filter
    fun ab => ab.2 ≤ ab.1 ∧ subdiagramCount (fromRows [ab.1,ab.2,1]) = m

private theorem mem_threeRowPairs {m a b : ℕ} :
    (a,b) ∈ threeRowPairs m ↔ b ≤ a ∧ subdiagramCount (fromRows [a,b,1]) = m := by
  classical
  simp only [threeRowPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · rw [← h.2]
    exact Nat.lt_of_succ_le (by
      simpa only [rowLen_fromRows_cons] using rowLen_succ_le_subdiagramCount (fromRows [a,b,1]))
  · exact Nat.lt_of_succ_le (Nat.le_sqrt'.mpr (h.2 ▸ three_rows_width_bound h.1))

private theorem card_threeRowPairs (m : ℕ) : (threeRowPairs m).card ≤ m.sqrt := by
  rw [← Finset.card_range m.sqrt]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro ab hab
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd (hbd : b = d)
    subst d
    obtain ⟨hba, ha⟩ := mem_threeRowPairs.mp hab
    obtain ⟨hbc, hc⟩ := mem_threeRowPairs.mp hcd
    have he : (a + 1) * (2 * b + 1) = (c + 1) * (2 * b + 1) := by
      rw [← (three_rows_moments a b hba).1, ← (three_rows_moments c b hbc).1, ha, hc]
    have he' := (Nat.mul_left_inj (show 2 * b + 1 ≠ 0 by omega)).mp he
    congr
    omega

private theorem card_range_filtered_residue (L m r : ℕ) (hm : 0 < m) (hd : m ∣ L) :
    ((Finset.range L).filter fun n => n % m = r).card ≤ L / m := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm]
  have hcard : ((Finset.range (m * k)).filter fun n => n % m = r).card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / m)
    · intro n hn
      rw [Finset.mem_coe] at hn
      rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul hm, mul_comm]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    · intro n hn t ht he
      rw [Finset.mem_coe, Finset.mem_filter] at hn ht
      change n / m = t / m at he
      calc
        n = n % m + m * (n / m) := (Nat.mod_add_div _ _).symm
        _ = t % m + m * (t / m) := by rw [hn.2, ht.2, he]
        _ = t := Nat.mod_add_div _ _
  simpa only [Finset.card_range] using hcard

private def smoothThreeRowPeriod (ij : ℕ × ℕ) : ℕ := 2 ^ ij.1 * 3 ^ ij.2

private theorem smoothThreeRowPeriod_pos (ij : ℕ × ℕ) : 0 < smoothThreeRowPeriod ij := by
  unfold smoothThreeRowPeriod
  positivity

set_option maxHeartbeats 800000 in
private theorem summable_smoothThreeRowPeriods :
    Summable fun ij : ℕ × ℕ =>
      ((smoothThreeRowPeriod ij).sqrt : ℝ) / (smoothThreeRowPeriod ij : ℝ) := by
  let c : ℝ := (√2)⁻¹
  let d : ℝ := (√3)⁻¹
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hc : c < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two
  have hd : d < 1 := inv_lt_one_of_one_lt₀
    (Real.one_lt_sqrt_two.trans (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
  have sc : Summable (fun n : ℕ => c ^ n) := summable_geometric_of_lt_one hc₀ hc
  have sd : Summable (fun n : ℕ => d ^ n) := summable_geometric_of_lt_one hd₀ hd
  have ss : Summable fun ij : ℕ × ℕ => c ^ ij.1 * d ^ ij.2 := by
    apply (summable_prod_of_nonneg (show (0 : ℕ × ℕ → ℝ) ≤
      (fun ij => c ^ ij.1 * d ^ ij.2) from fun ij => by positivity)).mpr
    refine ⟨fun i => sd.mul_left (c ^ i), ?_⟩
    simp_rw [tsum_mul_left]
    exact sc.mul_right _
  refine ss.of_nonneg_of_le (fun _ => by positivity) fun ij => ?_
  let m := smoothThreeRowPeriod ij
  have hm : 0 < (m : ℝ) := by exact_mod_cast smoothThreeRowPeriod_pos ij
  have h : (m.sqrt : ℝ) ≤ √(m : ℝ) := by
    apply (Real.le_sqrt (by positivity) hm.le).mpr
    exact_mod_cast Nat.sqrt_le' m
  have he : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt hm.le
  change (m.sqrt : ℝ) / (m : ℝ) ≤ _
  calc
    _ ≤ √(m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right h hm.le
    _ = (√(m : ℝ))⁻¹ := by
      apply (div_eq_iff hm.ne').mpr
      calc
        √(m : ℝ) = (√(m : ℝ))⁻¹ * (√(m : ℝ) * √(m : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hm).ne', one_mul]
        _ = (√(m : ℝ))⁻¹ * (m : ℝ) := congrArg _ he
    _ = c ^ ij.1 * d ^ ij.2 := by
      have sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = (√x) ^ n := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih, pow_succ]
      simp only [m, smoothThreeRowPeriod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, c, d]
      rw [Real.sqrt_mul (by positivity), sqrt_pow (by norm_num), sqrt_pow (by norm_num), mul_inv, inv_pow, inv_pow]

private theorem exists_residue_avoiding_smooth_periods (B : Finset (ℕ × ℕ))
    (hB : ∑ ij ∈ B, ((smoothThreeRowPeriod ij).sqrt : ℝ) / (smoothThreeRowPeriod ij : ℝ) < 1) :
    ∃ n, ∀ ij ∈ B, ∀ a b : ℕ, b ≤ a →
      subdiagramCount (fromRows [a,b,1]) = smoothThreeRowPeriod ij →
      ¬ tailMatches (fromRows [a,b,1]) n := by
  classical
  let L := ∏ ij ∈ B, smoothThreeRowPeriod ij
  have hL : 0 < L := Nat.pos_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun ij _ => (smoothThreeRowPeriod_pos ij).ne')
  let bad (ij : ℕ × ℕ) :=
    let m := smoothThreeRowPeriod ij
    (threeRowPairs m).biUnion fun ab => (Finset.range L).filter
      (fun n => n % m = tailBase (fromRows [ab.1,ab.2,1]) % m)
  have hbad (ij : ℕ × ℕ) (hi : ij ∈ B) :
      ((bad ij).card : ℝ) ≤ (L : ℝ) * (((smoothThreeRowPeriod ij).sqrt : ℝ) / (smoothThreeRowPeriod ij : ℝ)) := by
    let m := smoothThreeRowPeriod ij
    have hm : 0 < m := smoothThreeRowPeriod_pos ij
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hdiv : m ∣ L := Finset.dvd_prod_of_mem smoothThreeRowPeriod hi
    have hcard : (bad ij).card ≤ m.sqrt * (L / m) :=
      (Finset.card_biUnion_le_card_mul _ _ _
        (fun ab _ => card_range_filtered_residue L m _ hm hdiv)).trans
        (Nat.mul_le_mul_right _ (card_threeRowPairs m))
    change ((bad ij).card : ℝ) ≤ (L : ℝ) * ((m.sqrt : ℝ) / (m : ℝ))
    calc
      _ ≤ ((m.sqrt * (L / m) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = _ := by rw [Nat.cast_mul, Nat.cast_div hdiv hm'.ne']; ring
  have hsmall : ((B.biUnion bad).card : ℝ) < (L : ℝ) := calc
    _ ≤ ∑ ij ∈ B, ((bad ij).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ ij ∈ B, (L : ℝ) * (((smoothThreeRowPeriod ij).sqrt : ℝ) / (smoothThreeRowPeriod ij : ℝ)) :=
      Finset.sum_le_sum hbad
    _ < _ := by
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hB (show 0 < (L : ℝ) by exact_mod_cast hL)
  have hsmall' : (B.biUnion bad).card < (Finset.range L).card := by
    rw [Finset.card_range]
    exact_mod_cast hsmall
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall'
  refine ⟨n, fun ij hi a b hab he hm => hn (Finset.mem_biUnion.mpr ⟨ij, hi, ?_⟩)⟩
  have hp := mem_threeRowPairs.mpr ⟨hab, he⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(a,b), hp, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · assumption
  · simpa only [tailMatches, Nat.ModEq, he] using hm.symm

private theorem factorization_smoothThreeRowPeriod (m : ℕ) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬p ∣ m) :
    m = smoothThreeRowPeriod (m.factorization 2, m.factorization 3) := by
  have hsub : m.primeFactors ⊆ {2,3} := by
    intro p hp
    obtain ⟨hp', hd, -⟩ := Nat.mem_primeFactors.mp hp
    have hp2 := hp'.two_le
    have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp'
    have hp5 : p < 5 := by by_contra! hh; exact h p hp' hh hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have he :
      (∏ p ∈ m.primeFactors, p ^ m.factorization p) = ∏ p ∈ ({2,3} : Finset ℕ), p ^ m.factorization p := by
    apply Finset.prod_subset hsub
    intro p hp hnot
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot
    rw [hnot, pow_zero]
  have he' := Nat.prod_factorization_pow_eq_self hm.ne'
  change (∏ p ∈ m.factorization.support, p ^ m.factorization p) = m at he'
  rw [Nat.support_factorization, he] at he'
  simpa [smoothThreeRowPeriod] using he'.symm

private theorem coprime_smoothThreeRowPeriod (ij : ℕ × ℕ) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p.Coprime (smoothThreeRowPeriod ij) := by
  unfold smoothThreeRowPeriod
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨Nat.Coprime.pow_right _ ?_, Nat.Coprime.pow_right _ ?_⟩
  · exact hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  · exact hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega

private theorem exists_avoiding_large_threeRowPairs :
    ∃ N : ℕ, ∀ T : Finset (ℕ × ℕ), ∃ n : ℕ,
      ∀ ab ∈ T, ab.2 ≤ ab.1 → N < subdiagramCount (fromRows [ab.1,ab.2,1]) →
        ¬ tailMatches (fromRows [ab.1,ab.2,1]) n := by
  classical
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp summable_smoothThreeRowPeriods 1 one_pos
  let N := S.sup smoothThreeRowPeriod
  use N
  intro T
  let diag (ab : ℕ × ℕ) := fromRows [ab.1,ab.2,1]
  let m (ab : ℕ × ℕ) := subdiagramCount (diag ab)
  let ij (ab : ℕ × ℕ) := ((m ab).factorization 2, (m ab).factorization 3)
  let T₀ := T.filter fun ab => N < m ab ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → ¬p ∣ m ab
  let B := T₀.image ij
  have disjoint : Disjoint B S := by
    rw [Finset.disjoint_left]
    intro v hv hs
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hv
    have hab' := (Finset.mem_filter.mp hab).2
    have he := factorization_smoothThreeRowPeriod (m ab) (count_pos (diag ab)) hab'.2
    exact (not_le_of_gt hab'.1) (he.symm ▸ (Finset.le_sup (f := smoothThreeRowPeriod) hs))
  have hsum : ∑ v ∈ B, ((smoothThreeRowPeriod v).sqrt : ℝ) / (smoothThreeRowPeriod v : ℝ) < 1 := by
    have hs := hS B disjoint
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun v _ => by positivity)] at hs
  obtain ⟨x, hx⟩ := exists_residue_avoiding_smooth_periods B hsum
  let L := ∏ v ∈ B, smoothThreeRowPeriod v
  have hL : 0 < L := Nat.pos_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun v _ => (smoothThreeRowPeriod_pos v).ne')
  let P := T.biUnion fun ab => (m ab).primeFactors.filter (fun p => 5 ≤ p)
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨ab, _, hp⟩ := Finset.mem_biUnion.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hr (p : ℕ) : ∃ r : ℕ, p ∈ P → ∀ (a b : ℕ), b ≤ a →
      p ∣ subdiagramCount (fromRows [a,b,1]) → ¬ tailBase (fromRows [a,b,1]) ≡ r [MOD p] := by
    by_cases h : p ∈ P
    · obtain ⟨r, _, hr⟩ := exists_prime_residue_avoiding_three_rows p (hp p h).1 (hp p h).2
      exact ⟨r, fun _ => hr⟩
    exact ⟨0, fun h' => (h h').elim⟩
  choose r hr using hr
  let s (p : ℕ) := if p = 0 then L else p
  let t (p : ℕ) := if p = 0 then x else r p
  have hs (p : ℕ) (h : p ∈ insert 0 P) : s p ≠ 0 := by
    by_cases he : p = 0
    · simpa [s, he] using hL.ne'
    · simp [s, he]
  have hcopL (p : ℕ) (h : p ∈ P) : p.Coprime L := by
    exact Nat.coprime_prod_right_iff.mpr fun v _ => coprime_smoothThreeRowPeriod v (hp p h).1 (hp p h).2
  have hcop : Set.Pairwise (↑(insert 0 P) : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro p hp' q hq' hne
    simp only [Finset.mem_coe, Finset.mem_insert] at hp' hq'
    change (s p).Coprime (s q)
    rcases hp' with rfl | hp'
    · rcases hq' with rfl | hq'
      · exact (hne rfl).elim
      · simpa [s, (hp q hq').1.ne_zero] using (hcopL q hq').symm
    · rcases hq' with rfl | hq'
      · simpa [s, (hp p hp').1.ne_zero] using hcopL p hp'
      · simpa [s, (hp p hp').1.ne_zero, (hp q hq').1.ne_zero] using
          ((hp p hp').1.coprime_iff_not_dvd.mpr fun h =>
             hne ((Nat.prime_dvd_prime_iff_eq (hp p hp').1 (hp q hq').1).mp h))
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset t s (insert 0 P) hs hcop
  refine ⟨n, fun ab hab hw hlarge hm => ?_⟩
  by_cases he : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬p ∣ m ab
  · have hi : ij ab ∈ B :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hab, hlarge, he⟩)
    have hM : m ab = smoothThreeRowPeriod (ij ab) :=
      factorization_smoothThreeRowPeriod (m ab) (count_pos (diag ab)) he
    have hn₀ : n ≡ x [MOD L] := by simpa [s, t] using hn 0 (Finset.mem_insert_self 0 P)
    have hdiv : m ab ∣ L := hM ▸ Finset.dvd_prod_of_mem smoothThreeRowPeriod hi
    exact hx _ hi _ _ hw hM (hm.trans (hn₀.of_dvd hdiv))
  · have hex : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ m ab := by
      by_contra hh
      exact he (fun p hp h5 hd => hh ⟨p, hp, h5, hd⟩)
    obtain ⟨p, hprime, h5, hd⟩ := hex
    have hp' : p ∈ P := Finset.mem_biUnion.mpr ⟨ab, hab,
      Finset.mem_filter.mpr ⟨hprime.mem_primeFactors hd (count_pos (diag ab)).ne', h5⟩⟩
    have hn' : n ≡ r p [MOD p] := by
      simpa [s, t, hprime.ne_zero] using hn p (Finset.mem_insert_of_mem hp')
    exact hr p hp' _ _ hw hd ((hm.of_dvd hd).trans hn')

open Filter

/-- One compatible residue profile has only finitely many matches among the tails with rows
`[a,b,1]`. -/
theorem exists_profile_finitely_many_three_row_matches :
    ∃ R : ResidueProfile, {μ : YoungDiagram |
      (∃ a b : ℕ, b ≤ a ∧ μ = fromRows [a,b,1]) ∧ profileMatches R μ}.Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_avoiding_large_threeRowPairs
  let avoid (T : Finset (ℕ × ℕ)) : Set ℕ := {n | ∀ ab ∈ T, ab.2 ≤ ab.1 →
    N < subdiagramCount (fromRows [ab.1,ab.2,1]) → ¬ tailMatches (fromRows [ab.1,ab.2,1]) n}
  let f (T : Finset (ℕ × ℕ)) : Filter ℕ := Filter.principal (avoid T)
  have hmono {T U : Finset (ℕ × ℕ)} (h : T ⊆ U) : f U ≤ f T := by
    apply Filter.principal_mono.mpr
    exact fun n hn ab hab => hn ab (h hab)
  have hdir : Directed (· ≥ ·) f := fun T U =>
    ⟨T ∪ U, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  have : NeBot (⨅ T, f T) := Filter.iInf_neBot_of_directed' hdir
    (fun T => Filter.principal_neBot_iff.mpr (hN T))
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (⨅ T, f T)
  obtain ⟨R, hR⟩ := exists_profile_eventually U
  refine ⟨R, ?_⟩
  have hbound {a b : ℕ} (hab : b ≤ a) (hm : profileMatches R (fromRows [a,b,1])) :
      subdiagramCount (fromRows [a,b,1]) ≤ N := by
    by_contra! hM
    let μ := fromRows [a,b,1]
    have hu : ∀ᶠ n in (U : Filter ℕ), n ∈ avoid {(a,b)} :=
      Filter.le_principal_iff.mp (hU.trans (iInf_le f {(a,b)}))
    obtain ⟨n, hn, hres⟩ := (hu.and (hR _ (count_pos μ))).exists
    apply hn (a,b) (Finset.mem_singleton_self _) hab hM
    exact hm.trans hres.symm
  let fin := ((Finset.range N) ×ˢ (Finset.range N)).image
    fun ab : ℕ × ℕ => fromRows [ab.1,ab.2,1]
  apply fin.finite_toSet.subset
  rintro μ ⟨⟨a,b,hab,rfl⟩,hm⟩
  have ha := rowLen_succ_le_subdiagramCount (fromRows [a,b,1])
  rw [rowLen_fromRows_cons] at ha
  have hM := hbound hab hm
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩

end ThreeRowObstruction

section BottomWidthDivisibility

private theorem capWidth_fromRows_eq_replicate (rows : List ℕ) (c : ℕ)
    (h : ∀ a ∈ rows, c ≤ a) :
    capWidth c (fromRows rows) = fromRows (List.replicate rows.length c) := by
  induction rows with
  | nil => simp [fromRows, capWidth_bot]
  | cons a rows ih =>
    rw [capWidth_fromRows_cons, min_eq_left (h _ (List.mem_cons_self ..))]
    simp only [List.length_cons, List.replicate_succ, fromRows]
    congr 1
    refine (ih (fun w hw => h w (List.mem_cons_of_mem _ hw))).trans (capWidth_eq_self ?_).symm
    cases rows <;> simp [fromRows, List.replicate_succ]

private theorem rowLen_replicate_le (h c : ℕ) :
    (fromRows (List.replicate h c)).rowLen 0 ≤ c := by
  cases h <;> simp [fromRows, List.replicate_succ]

private theorem prependRow_replicate (h c : ℕ) :
    fromRows (List.replicate (h + 1) c) =
      prependRow c (fromRows (List.replicate h c)) (rowLen_replicate_le h c) := by
  simp only [List.replicate_succ, fromRows]
  congr 1
  exact capWidth_eq_self (rowLen_replicate_le h c)

private theorem sum_range_add_choose_succ (c h : ℕ) :
    ∑ k ∈ Finset.range (c + 1), (k + h).choose (h + 1) = (c + h + 1).choose (h + 2) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show c.succ + 1 = c + 1 + 1 by omega, Finset.sum_range_succ, ih,
      show c.succ + h + 1 = (c + h + 1) + 1 by omega, show c + 1 + h = c + h + 1 by omega]
    calc
      _ = (c + h + 1).choose (h + 1) + (c + h + 1).choose (h + 2) := add_comm _ _
      _ = _ := (Nat.choose_succ_succ' (c + h + 1) (h + 1)).symm

private theorem rectangle_row_moments (h c : ℕ) :
    subdiagramCount (fromRows (List.replicate h c)) = (c + h).choose h ∧
    firstRowSum (fromRows (List.replicate h c)) = h * (c + h).choose (h + 1) := by
  induction h generalizing c with
  | zero => simp [fromRows, firstRowSum]
  | succ h ih =>
    let μ := fromRows (List.replicate h c)
    rw [prependRow_replicate, subdiagramCount_prependRow_sum, firstRowSum_prependRow]
    have hcount (k : ℕ) (hk : k ∈ Finset.range (c + 1)) :
        subdiagramCount (capWidth k μ) = (k + h).choose h := by
      have hkc := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hcap : capWidth k μ = fromRows (List.replicate h k) := by
        simpa only [μ, List.length_replicate] using
          capWidth_fromRows_eq_replicate (List.replicate h c) k
            (fun a ha => (List.eq_of_mem_replicate ha) ▸ hkc)
      rw [hcap, (ih k).1]
    constructor
    · calc
        _ = ∑ k ∈ Finset.range (c + 1), (k + h).choose h :=
          Finset.sum_congr rfl hcount
        _ = _ := Nat.sum_range_add_choose c h
    · calc
        _ = ∑ k ∈ Finset.range (c + 1), (h + 1) * (k + h).choose (h + 1) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hcount k hk]
          simpa only [Nat.add_sub_cancel, mul_comm] using (Nat.choose_succ_right_eq (k + h) h).symm
        _ = _ := by
          rw [← Finset.mul_sum]
          rw [sum_range_add_choose_succ, Nat.add_assoc]

private theorem succ_dvd_mul_rectangle_count {c h : ℕ} :
    c + 1 ∣ h * subdiagramCount (fromRows (List.replicate h c)) := by
  rw [(rectangle_row_moments _ _).1]
  have he := Nat.choose_succ_right_eq (c + h) c
  rw [show c + h - c = h by omega] at he
  refine ⟨(c + h).choose (c + 1), ?_⟩
  rw [← Nat.choose_symm_add, mul_comm h, ← he, mul_comm]

private theorem succ_dvd_mul_rectangle_firstRowSum (c h : ℕ) :
    c + 1 ∣ (h + 1) * firstRowSum (fromRows (List.replicate h c)) := by
  rw [(rectangle_row_moments _ _).2]
  have he := Nat.choose_succ_right_eq (c + h) h
  rw [Nat.add_sub_cancel] at he
  rw [show (h + 1) * (h * (c + h).choose (h + 1)) = c * (h * (c + h).choose h) by
    calc
      _ = h * ((c + h).choose (h + 1) * (h + 1)) := by ring
      _ = h * ((c + h).choose h * c) := by rw [he]
      _ = _ := by ring]
  simpa only [(rectangle_row_moments _ _).1] using
    (succ_dvd_mul_rectangle_count (c := c) (h := h)).mul_left c

private theorem bottomWidth_dvd_scaled_cap_moments (rows : List ℕ) (c k L : ℕ)
    (hc : c ≤ k) (hrows : ∀ w ∈ rows, c ≤ w)
    (hL : ∀ d : ℕ, 0 < d → d ≤ rows.length + 2 → d ∣ L) :
    (c + 1 ∣ L * subdiagramCount (capWidth k (fromRows (rows ++ [c])))) ∧
      (c + 1 ∣ L * firstRowSum (capWidth k (fromRows (rows ++ [c])))) := by
  induction rows generalizing k with
  | nil =>
    have hcap : capWidth k (fromRows [c]) = fromRows [c] := capWidth_eq_self (by simpa using hc)
    simp only [List.nil_append, hcap]
    refine ⟨?_, ?_⟩
    · exact (succ_dvd_mul_rectangle_count (c := c) (h := 1)).trans
        (mul_dvd_mul (hL 1 (by decide) (by simp)) dvd_rfl)
    · exact (succ_dvd_mul_rectangle_firstRowSum c 1).trans
        (mul_dvd_mul (hL 2 (by decide) (by simp)) dvd_rfl)
  | cons a rows ih =>
    let u := min k a
    have hu : c ≤ u := le_min hc (hrows _ (List.mem_cons_self ..))
    let μ := fromRows (rows ++ [c])
    have hw : (capWidth u μ).rowLen 0 ≤ u := by simp only [rowLen_capWidth, min_le_right]
    have hsplit : capWidth k (fromRows ((a :: rows) ++ [c])) = prependRow u (capWidth u μ) hw :=
      capWidth_fromRows_cons k a (rows ++ [c])
    rw [hsplit, subdiagramCount_prependRow_sum, firstRowSum_prependRow]
    have hc' (j : ℕ) (hj : j ∈ Finset.range (u + 1)) :
        capWidth j (capWidth u μ) = capWidth j μ := by
      rw [capWidth_capWidth, min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    have hC : (∑ j ∈ Finset.range (u + 1), subdiagramCount (capWidth j (capWidth u μ))) =
        ∑ j ∈ Finset.range (u + 1), subdiagramCount (capWidth j μ) :=
      Finset.sum_congr rfl fun j hj => by rw [hc' j hj]
    have hS : (∑ j ∈ Finset.range (u + 1), j * subdiagramCount (capWidth j (capWidth u μ))) =
        ∑ j ∈ Finset.range (u + 1), j * subdiagramCount (capWidth j μ) :=
      Finset.sum_congr rfl fun j hj => by rw [hc' j hj]
    rw [hC, hS]
    have hrec (j : ℕ) (hj : j ∈ Finset.Ico (c + 1) (u + 1)) :
        c + 1 ∣ L * subdiagramCount (capWidth j μ) := by
      have hjc : c ≤ j := (Nat.le_succ _).trans (Finset.mem_Ico.mp hj).1
      exact (ih j hjc (fun w hw' => hrows _ (List.mem_cons_of_mem _ hw'))
        (fun d hd hb => hL d hd (by simpa only [List.length_cons] using hb.trans (Nat.le_succ _)))).1
    let σ := fromRows (List.replicate (rows.length + 1) c)
    have hclip (j : ℕ) (hj : j ∈ Finset.range (c + 1)) :
        capWidth j μ = capWidth j σ := by
      have hjc := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have h₁ := capWidth_fromRows_eq_replicate (rows ++ [c]) j (by
        intro w hw'
        rcases List.mem_append.mp hw' with hh | hh
        · exact hjc.trans (hrows w (List.mem_cons_of_mem _ hh))
        · simp only [List.mem_singleton] at hh
          exact hh ▸ hjc)
      have h₂ := capWidth_fromRows_eq_replicate (List.replicate (rows.length + 1) c) j
        (fun w hw' => (List.eq_of_mem_replicate hw') ▸ hjc)
      simpa only [μ, σ, List.length_append, List.length_singleton, List.length_replicate] using
        h₁.trans (by simpa only [List.length_append, List.length_singleton, List.length_replicate] using h₂.symm)
    have hcC : ∑ j ∈ Finset.range (c + 1), subdiagramCount (capWidth j μ) =
        subdiagramCount (fromRows (List.replicate (rows.length + 2) c)) := by
      rw [show rows.length + 2 = (rows.length + 1) + 1 by omega, prependRow_replicate,
        subdiagramCount_prependRow_sum]
      exact Finset.sum_congr rfl fun j hj => congrArg subdiagramCount (hclip j hj)
    have hcS : ∑ j ∈ Finset.range (c + 1), j * subdiagramCount (capWidth j μ) =
        firstRowSum (fromRows (List.replicate (rows.length + 2) c)) := by
      rw [show rows.length + 2 = (rows.length + 1) + 1 by omega, prependRow_replicate,
        firstRowSum_prependRow]
      exact Finset.sum_congr rfl fun j hj => congrArg (fun v => j * subdiagramCount v) (hclip j hj)
    constructor
    · rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hu), hcC, mul_add]
      apply dvd_add
      · exact (succ_dvd_mul_rectangle_count (c := c) (h := rows.length + 2)).trans
          (mul_dvd_mul (hL (rows.length + 2) (by omega) (by simp)) dvd_rfl)
      · rw [Finset.mul_sum]
        exact Finset.dvd_sum hrec
    · rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hu), hcS, mul_add]
      apply dvd_add
      · exact (succ_dvd_mul_rectangle_firstRowSum c (rows.length + 2)).trans
          (mul_dvd_mul (hL (rows.length + 2 + 1) (by omega) (by simp [Nat.add_assoc])) dvd_rfl)
      · rw [Finset.mul_sum]
        apply Finset.dvd_sum
        intro j hj
        simpa only [Nat.mul_left_comm] using (hrec j hj).mul_left j

/-- The shortest row plus one divides both moments after multiplication by any common
multiple of the integers up to one more than the number of rows. -/
theorem bottomWidth_dvd_scaled_moments (rows : List ℕ) (c L : ℕ)
    (hrows : ∀ w ∈ rows, c ≤ w) (hL : ∀ d : ℕ, 0 < d → d ≤ rows.length + 2 → d ∣ L) :
    (c + 1 ∣ L * subdiagramCount (fromRows (rows ++ [c]))) ∧
      (c + 1 ∣ L * firstRowSum (fromRows (rows ++ [c]))) := by
  let μ := fromRows (rows ++ [c])
  have h := bottomWidth_dvd_scaled_cap_moments rows c (max c (μ.rowLen 0)) L
    (le_max_left _ _) hrows hL
  rw [show capWidth (max c (μ.rowLen 0)) μ = μ from capWidth_eq_self (le_max_right _ _)] at h
  exact h

private theorem coprime_count_firstRowSum_of_tailMatches {μ : YoungDiagram} {n : ℕ}
    (hm : tailMatches μ n) (hcop : (subdiagramCount μ).Coprime n) :
    (subdiagramCount μ).Coprime (firstRowSum μ) := by
  let m := subdiagramCount μ
  let s := firstRowSum μ
  have hb : m ∣ tailBase μ + s := by
    change subdiagramCount μ ∣ subdiagramCount (prependRow _ μ _) + firstRowSum μ
    rw [subdiagramCount_prependRow_add_firstRowSum]
    exact dvd_mul_left _ _
  have hm' : m ∣ n + s := Nat.modEq_zero_iff_dvd.mp
    ((hm.add_right s).symm.trans (Nat.modEq_zero_iff_dvd.mpr hb))
  have hg := Nat.gcd_dvd_right m s
  have hgn : m.gcd s ∣ n := by
    rw [← Nat.add_sub_cancel n s]
    exact Nat.dvd_sub ((Nat.gcd_dvd_left m s).trans hm') hg
  have hgd := Nat.dvd_gcd (Nat.gcd_dvd_left m s) hgn
  change m.gcd n = 1 at hcop
  rw [hcop] at hgd
  exact Nat.dvd_one.mp hgd

private theorem dvd_rowBound_lcm {h d : ℕ} (hd : 0 < d) (hb : d ≤ h) :
    d ∣ (Finset.range h).lcm Nat.succ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact Finset.dvd_lcm (f := Nat.succ) (Finset.mem_range.mpr (by omega))

/-- If a tail matches a residue coprime to its period, the shortest row plus one divides
the least common multiple of the integers up to one more than its height. -/
theorem bottomWidth_dvd_lcm_of_coprime_match (rows : List ℕ) (c n : ℕ)
    (hrows : ∀ w ∈ rows, c ≤ w)
    (hm : tailMatches (fromRows (rows ++ [c])) n)
    (hcop : (subdiagramCount (fromRows (rows ++ [c]))).Coprime n) :
    c + 1 ∣ (Finset.range (rows.length + 2)).lcm Nat.succ := by
  let L := (Finset.range (rows.length + 2)).lcm Nat.succ
  have hL (d : ℕ) (hd : 0 < d) (hb : d ≤ rows.length + 2) : d ∣ L :=
    dvd_rowBound_lcm hd hb
  obtain ⟨hC, hS⟩ := bottomWidth_dvd_scaled_moments rows c L hrows hL
  have hg := Nat.dvd_gcd hC hS
  rw [Nat.gcd_mul_left, show _ = 1 from coprime_count_firstRowSum_of_tailMatches hm hcop, mul_one] at hg
  exact hg

/-- In particular, the third row plus one of a three-row tail for a coprime residue
divides twelve. -/
theorem thirdRow_succ_dvd_twelve_of_coprime_match {a b c n : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (hm : tailMatches (fromRows [a,b,c]) n)
    (hcop : (subdiagramCount (fromRows [a,b,c])).Coprime n) :
    c + 1 ∣ 12 := by
  have h := bottomWidth_dvd_lcm_of_coprime_match [a,b] c n
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact hbc.trans hab
      · exact hbc)
    hm hcop
  have hL : (Finset.range ([a,b].length + 2)).lcm Nat.succ ∣ 12 := by
    apply Finset.lcm_dvd
    intro d hd
    have hd4 : d < 4 := Finset.mem_range.mp hd
    interval_cases d <;> decide
  exact h.trans hL

/-- A prime subdiagram count greater than the shortest row plus one imposes the same
divisibility bound on that row. -/
theorem bottomWidth_dvd_lcm_of_prime_count (rows : List ℕ) (c : ℕ)
    (hrows : ∀ w ∈ rows, c ≤ w)
    (hp : (subdiagramCount (fromRows (rows ++ [c]))).Prime)
    (hc : c + 1 < subdiagramCount (fromRows (rows ++ [c]))) :
    c + 1 ∣ (Finset.range (rows.length + 2)).lcm Nat.succ := by
  let L := (Finset.range (rows.length + 2)).lcm Nat.succ
  have hL (d : ℕ) (hd : 0 < d) (hb : d ≤ rows.length + 2) : d ∣ L :=
    dvd_rowBound_lcm hd hb
  have he := (bottomWidth_dvd_scaled_moments rows c L hrows hL).1
  have hcop : (subdiagramCount (fromRows (rows ++ [c]))).Coprime (c + 1) :=
    hp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hc) (Nat.le_of_dvd (by omega) h)
  exact hcop.symm.dvd_of_dvd_mul_right he

private theorem residue_zero_of_dvd_count_and_firstRowSum (R : ResidueProfile) {μ : YoungDiagram}
    (hm : profileMatches R μ) {d : ℕ} (hd : 0 < d)
    (hc : d ∣ subdiagramCount μ) (hs : d ∣ firstRowSum μ) : R.value d = 0 := by
  have hb : subdiagramCount μ ∣ tailBase μ + firstRowSum μ := by
    change subdiagramCount μ ∣ subdiagramCount (prependRow _ μ _) + firstRowSum μ
    rw [subdiagramCount_prependRow_add_firstRowSum]
    exact dvd_mul_left _ _
  have hdiv : d ∣ tailBase μ := by
    rw [← Nat.add_sub_cancel (tailBase μ) (firstRowSum μ)]
    exact Nat.dvd_sub (hc.trans hb) hs
  have h := R.compatible (count_pos μ) hd hc
  change tailBase μ % subdiagramCount μ = R.value (subdiagramCount μ) at hm
  rw [← hm, Nat.mod_mod_of_dvd _ hc, Nat.mod_eq_zero_of_dvd hdiv] at h
  exact h.symm

open scoped Nat

/-- If the odd moduli where a profile vanishes are bounded by `B`, the odd part
of the shortest row plus one of a matching tail is bounded in terms of its height and `B`. -/
theorem oddPart_bottomWidth_succ_le_of_profileMatches (R : ResidueProfile) (B : ℕ)
    (hB : ∀ d, 0 < d → d.Coprime 2 → R.value d = 0 → d ≤ B)
    (rows : List ℕ) (c : ℕ) (hrows : ∀ w ∈ rows, c ≤ w)
    (hm : profileMatches R (fromRows (rows ++ [c]))) :
    ordCompl[2] (c + 1) ≤ ordCompl[2] ((Finset.range (rows.length + 2)).lcm Nat.succ) * B := by
  let μ := fromRows (rows ++ [c])
  let L := (Finset.range (rows.length + 2)).lcm Nat.succ
  let g := (subdiagramCount μ).gcd (firstRowSum μ)
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => j.succ_ne_zero)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (count_pos μ)
  obtain ⟨hC, hS⟩ := bottomWidth_dvd_scaled_moments rows c L hrows
    (fun _ hd hb => dvd_rowBound_lcm hd hb)
  have hdiv : c + 1 ∣ L * g := by
    have h := Nat.dvd_gcd hC hS
    rwa [Nat.gcd_mul_left] at h
  have ddiv := Nat.ordCompl_dvd g 2
  have hpos := Nat.ordCompl_pos 2 hg.ne'
  have hz := residue_zero_of_dvd_count_and_firstRowSum R hm hpos
    (ddiv.trans (Nat.gcd_dvd_left _ _)) (ddiv.trans (Nat.gcd_dvd_right _ _))
  have hl := Nat.ordCompl_dvd_ordCompl_of_dvd hdiv 2
  rw [Nat.ordCompl_mul L g 2] at hl
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.ordCompl_pos 2 hL) hpos) hl
  exact hle.trans (Nat.mul_le_mul_left _ (hB _ hpos
    (Nat.coprime_ordCompl Nat.prime_two hg.ne').symm hz))

/-- In particular, the odd part of the shortest row plus one is subject to such a bound for
any profile with finitely many matching tails. -/
theorem finite_profile_matches_bounds_oddPart_bottomWidth (R : ResidueProfile)
    (hf : {μ | profileMatches R μ}.Finite) :
    ∃ B : ℕ, ∀ (rows : List ℕ) (c : ℕ), (∀ w ∈ rows, c ≤ w) →
      profileMatches R (fromRows (rows ++ [c])) →
      ordCompl[2] (c + 1) ≤ ordCompl[2] ((Finset.range (rows.length + 2)).lcm Nat.succ) * B := by
  have h : ∃ B : ℕ, ∀ d, 0 < d → d.Coprime 2 → R.value d = 0 → d ≤ B := by
    by_contra! hh
    apply infinite_profile_matches_of_unbounded_zero_one R ?_ hf
    intro B
    obtain ⟨d, _, hcop, hz, hlt⟩ := hh B
    exact ⟨d, hlt, hcop, by omega⟩
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun rows c hw hm => oddPart_bottomWidth_succ_le_of_profileMatches R B hB rows c hw hm⟩

end BottomWidthDivisibility

section FirstRowVariance

/-- The sum of squared first-row lengths among the subdiagrams. -/
noncomputable def firstRowSquareSum (μ : YoungDiagram) : ℕ :=
  ∑ ν ∈ subdiagramFinset μ, (ν.rowLen 0) ^ 2

private theorem two_sum_width_interval_add_sq (a w : ℕ) (ha : a ≤ w) :
    2 * (∑ k ∈ Finset.Ico a (w + 1), k) + a ^ 2 = w * (w + 1) + a := by
  have h := Finset.sum_range_add_sum_Ico id (ha.trans (Nat.le_succ _))
  have hs := congrArg (fun x : ℕ => x * 2) h
  dsimp only [id] at hs
  rw [Nat.add_mul, Finset.sum_range_id_mul_two, Finset.sum_range_id_mul_two,
    Nat.succ_sub_one, mul_comm (w + 1) w] at hs
  have he : a * (a - 1) + a = a ^ 2 := by
    cases a with
    | zero => simp
    | succ a => simp only [Nat.add_sub_cancel]; ring
  simp only [Nat.succ_eq_add_one] at hs
  rw [Nat.mul_comm 2]
  omega

private theorem firstRowSum_prependRow_moment (σ : YoungDiagram) {w : ℕ} (hw : σ.rowLen 0 ≤ w) :
    2 * firstRowSum (prependRow w σ hw) + firstRowSquareSum σ =
      w * (w + 1) * subdiagramCount σ + firstRowSum σ := by
  classical
  let s := subdiagramFinset σ
  have h : firstRowSum (prependRow w σ hw) =
      ∑ ν ∈ s, ∑ k ∈ Finset.Ico (ν.rowLen 0) (w + 1), k := by
    rw [firstRowSum_prependRow]
    calc
      _ = ∑ k ∈ Finset.range (w + 1), ∑ ν ∈ s, if ν.rowLen 0 ≤ k then k else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← card_subdiagramFinset, subdiagramFinset_capWidth, ← Finset.sum_filter]
        simp [s, mul_comm]
      _ = ∑ ν ∈ s, ∑ k ∈ Finset.range (w + 1), if ν.rowLen 0 ≤ k then k else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ν _
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp [and_comm]
  rw [h, firstRowSquareSum, firstRowSum, ← card_subdiagramFinset]
  change 2 * (∑ ν ∈ s, ∑ k ∈ Finset.Ico (ν.rowLen 0) (w + 1), k) +
      (∑ ν ∈ s, (ν.rowLen 0) ^ 2) = w * (w + 1) * s.card + (∑ ν ∈ s, ν.rowLen 0)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ ν ∈ s, (w * (w + 1) + ν.rowLen 0) := by
      apply Finset.sum_congr rfl
      intro ν hν
      exact two_sum_width_interval_add_sq _ _ ((rowLen_mono (mem_subdiagramFinset.mp hν) 0).trans hw)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]

/-- The numerator of the residue for all new tails with fixed rows below their first row. -/
noncomputable def rowVarianceNumerator (σ : YoungDiagram) : ℤ :=
  (subdiagramCount σ : ℤ) * firstRowSquareSum σ - (firstRowSum σ : ℤ) ^ 2

private theorem firstRowSum_variance_factorization (σ : YoungDiagram) {w : ℕ} (hw : σ.rowLen 0 ≤ w) :
    let μ := prependRow w σ hw
    2 * (subdiagramCount σ : ℤ) * (firstRowSum μ : ℤ) + rowVarianceNumerator σ =
      (subdiagramCount μ : ℤ) * ((w : ℤ) * (subdiagramCount σ : ℤ) + (firstRowSum σ : ℤ)) := by
  let μ := prependRow w σ hw
  have hC : (subdiagramCount μ : ℤ) + (firstRowSum σ : ℤ) =
      ((w : ℤ) + 1) * (subdiagramCount σ : ℤ) := by
    exact_mod_cast subdiagramCount_prependRow_add_firstRowSum σ hw
  have hS : 2 * (firstRowSum μ : ℤ) + (firstRowSquareSum σ : ℤ) =
      (w : ℤ) * ((w : ℤ) + 1) * (subdiagramCount σ : ℤ) + (firstRowSum σ : ℤ) := by
    exact_mod_cast firstRowSum_prependRow_moment σ hw
  dsimp only [rowVarianceNumerator]
  linear_combination (subdiagramCount σ : ℤ) * hS -
    ((w : ℤ) * (subdiagramCount σ : ℤ) + (firstRowSum σ : ℤ)) * hC

/-- Once a row is added to a fixed diagram, multiplying its resulting tail residue by
twice the old count gives the numerator of the old first-row variance. -/
theorem tailBase_prependRow_scaled_modEq (σ : YoungDiagram) {w : ℕ} (hw : σ.rowLen 0 ≤ w) :
    let μ := prependRow w σ hw
    2 * (subdiagramCount σ : ℤ) * (tailBase μ : ℤ) ≡ rowVarianceNumerator σ
      [ZMOD (subdiagramCount μ : ℤ)] := by
  let μ := prependRow w σ hw
  have hdiv : (subdiagramCount μ : ℤ) ∣
      2 * (subdiagramCount σ : ℤ) * (firstRowSum μ : ℤ) - -rowVarianceNumerator σ :=
    ⟨(w : ℤ) * (subdiagramCount σ : ℤ) + (firstRowSum σ : ℤ),
      by simpa only [sub_neg_eq_add] using firstRowSum_variance_factorization σ hw⟩
  simpa only [neg_neg] using tailBase_scaled_modEq μ hdiv

/-- With all but the first two rows fixed, an exact subdiagram count is equivalent
to a factorization of an affine function of that count. -/
theorem subdiagramCount_prependTwoRows_eq_iff_factorization (σ : YoungDiagram) {u w : ℕ}
    (hu : σ.rowLen 0 ≤ u) (hw : u ≤ w) (n : ℕ) :
    let μ := prependRow u σ hu
    let ν := prependRow w μ ((rowLen_prependRow _ _).le.trans hw)
    subdiagramCount ν = n ↔
      2 * (subdiagramCount σ : ℤ) * (n : ℤ) - rowVarianceNumerator σ =
        (subdiagramCount μ : ℤ) *
          ((2 * ((w : ℤ) + 1) - (u : ℤ)) * (subdiagramCount σ : ℤ) - (firstRowSum σ : ℤ)) := by
  let μ := prependRow u σ hu
  let ν := prependRow w μ ((rowLen_prependRow _ _).le.trans hw)
  let L : ℤ := subdiagramCount σ
  let S : ℤ := firstRowSum σ
  let F : ℤ := rowVarianceNumerator σ
  have hcount : (subdiagramCount ν : ℤ) + (firstRowSum μ : ℤ) =
      ((w : ℤ) + 1) * (subdiagramCount μ : ℤ) := by
    exact_mod_cast subdiagramCount_prependRow_add_firstRowSum μ
      ((rowLen_prependRow _ _).le.trans hw)
  have hvar := firstRowSum_variance_factorization σ hu
  have hproduct : 2 * L * (subdiagramCount ν : ℤ) - F =
      (subdiagramCount μ : ℤ) * ((2 * ((w : ℤ) + 1) - (u : ℤ)) * L - S) := by
    dsimp only [L, S, F]
    linear_combination 2 * (subdiagramCount σ : ℤ) * hcount - hvar
  change subdiagramCount ν = n ↔
    2 * L * (n : ℤ) - F =
      (subdiagramCount μ : ℤ) * ((2 * ((w : ℤ) + 1) - (u : ℤ)) * L - S)
  constructor
  · intro h
    rwa [h] at hproduct
  · intro h
    have hp : 0 < L := by dsimp [L]; exact_mod_cast count_pos σ
    have he : 2 * L * ((subdiagramCount ν : ℤ) - (n : ℤ)) = 0 := by
      linear_combination hproduct - h
    have hsub := (mul_eq_zero.mp he).resolve_left (by positivity)
    exact_mod_cast sub_eq_zero.mp hsub

/-- Conditions on a factor pair that realize two ordered rows above a fixed diagram. -/
structure AdmissibleRowFactors (σ : YoungDiagram) (n : ℕ) (x y : ℤ) : Prop where
  product : x * y = 2 * (subdiagramCount σ : ℤ) * (n : ℤ) - rowVarianceNumerator σ
  left_modulus : (subdiagramCount σ : ℤ) ∣ x + (firstRowSum σ : ℤ)
  right_modulus : (subdiagramCount σ : ℤ) ∣ y + (firstRowSum σ : ℤ)
  width : ((σ.rowLen 0 : ℤ) + 1) * (subdiagramCount σ : ℤ) ≤ x + (firstRowSum σ : ℤ)
  order : x + (subdiagramCount σ : ℤ) ≤ y
  parity : 2 * (subdiagramCount σ : ℤ) ∣ x + y + 2 * (firstRowSum σ : ℤ) - (subdiagramCount σ : ℤ)

/-- An admissible factor pair constructs two ordered rows with the desired exact count. -/
theorem exists_prependTwoRows_of_factorization {σ : YoungDiagram} {n : ℕ} {x y : ℤ}
    (h : AdmissibleRowFactors σ n x y) :
    ∃ u w : ℕ, ∃ hu : σ.rowLen 0 ≤ u, ∃ hw : u ≤ w,
      (subdiagramCount (prependRow u σ hu) : ℤ) = x ∧
      subdiagramCount (prependRow w (prependRow u σ hu)
        ((rowLen_prependRow _ _).le.trans hw)) = n := by
  obtain ⟨hprod, hx, hy, hsize, horder, hpar⟩ := h
  let L : ℤ := subdiagramCount σ
  let S : ℤ := firstRowSum σ
  have hp : 0 < L := by dsimp [L]; exact_mod_cast count_pos σ
  obtain ⟨A, hA⟩ : L ∣ x + S := hx
  obtain ⟨B, hB⟩ : L ∣ y + S := hy
  obtain ⟨t, ht⟩ : 2 * L ∣ x + y + 2 * S - L := hpar
  have ha : (σ.rowLen 0 : ℤ) + 1 ≤ A := by
    have h : ((σ.rowLen 0 : ℤ) + 1) * L ≤ A * L := hsize.trans_eq (hA.trans (mul_comm L A))
    exact (mul_le_mul_iff_left₀ hp).mp h
  have hb : A + 1 ≤ B := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have horder' : x + L ≤ y := horder
    linarith only [hA, hB, horder']
  have he : L * (A + B - 1 - 2 * t) = 0 := by linear_combination ht - hA - hB
  have ht' := (mul_eq_zero.mp he).resolve_left hp.ne'
  let u := (A - 1).toNat
  let w := (t - 1).toNat
  have hu' : (u : ℤ) = A - 1 := Int.toNat_of_nonneg (by omega)
  have hw' : (w : ℤ) = t - 1 := Int.toNat_of_nonneg (by omega)
  have hu : σ.rowLen 0 ≤ u := by exact_mod_cast (show (σ.rowLen 0 : ℤ) ≤ (u : ℤ) by omega)
  have hw : u ≤ w := by exact_mod_cast (show (u : ℤ) ≤ (w : ℤ) by omega)
  let μ := prependRow u σ hu
  have hC : (subdiagramCount μ : ℤ) + S = ((u : ℤ) + 1) * L := by
    dsimp only [S, L]
    exact_mod_cast subdiagramCount_prependRow_add_firstRowSum σ hu
  have hμ : (subdiagramCount μ : ℤ) = x := by
    rw [hu'] at hC
    linear_combination hC - hA
  have hY : (2 * ((w : ℤ) + 1) - (u : ℤ)) * L - S = y := by
    rw [hu', hw']
    rw [show 2 * (t - 1 + 1) - (A - 1) = B by omega]
    linarith only [hB]
  refine ⟨u, w, hu, hw, hμ, (subdiagramCount_prependTwoRows_eq_iff_factorization σ hu hw n).mpr ?_⟩
  change 2 * L * (n : ℤ) - rowVarianceNumerator σ =
    (subdiagramCount μ : ℤ) * ((2 * ((w : ℤ) + 1) - (u : ℤ)) * L - S)
  rw [hμ, hY]
  exact hprod.symm

private theorem dropFirstRow_fits (μ : YoungDiagram) : (dropFirstRow μ).rowLen 0 ≤ μ.rowLen 0 :=
  rowLen_mono (fun ⟨i,_j⟩ h => μ.up_left_mem (Nat.le_succ i) le_rfl (mem_dropFirstRow.mp h)) 0

private theorem prependRow_congr {σ τ : YoungDiagram} {v w : ℕ}
    (hσ : σ.rowLen 0 ≤ v) (hτ : τ.rowLen 0 ≤ w) (h : σ = τ) (he : v = w) :
    prependRow v σ hσ = prependRow w τ hτ := by
  subst τ
  subst w
  rfl

private theorem eq_of_dropFirstRow_eq_of_count_eq {μ ν : YoungDiagram}
    (hd : dropFirstRow μ = dropFirstRow ν) (hc : subdiagramCount μ = subdiagramCount ν) : μ = ν := by
  let σ := dropFirstRow μ
  have hf : σ.rowLen 0 ≤ ν.rowLen 0 := by
    dsimp [σ]
    rw [hd]
    exact dropFirstRow_fits ν
  have hμ : prependRow (μ.rowLen 0) σ (dropFirstRow_fits μ) = μ :=
    prepend_dropFirstRow rfl (dropFirstRow_fits μ)
  have hν : prependRow (ν.rowLen 0) σ hf = ν :=
    (prependRow_congr hf (dropFirstRow_fits ν) hd rfl).trans (prepend_dropFirstRow rfl _)
  have hCμ := subdiagramCount_prependRow_add_firstRowSum σ (dropFirstRow_fits μ)
  have hCν := subdiagramCount_prependRow_add_firstRowSum σ hf
  rw [hμ, hc] at hCμ
  rw [hν] at hCν
  have hwidth := (Nat.mul_left_inj (count_pos σ).ne').mp (hCμ.symm.trans hCν)
  have hwidth' : μ.rowLen 0 = ν.rowLen 0 := by omega
  exact hμ.symm.trans ((prependRow_congr _ _ rfl hwidth').trans hν)

/-- Counts the exact fiber by admissible pairs consisting of the fixed lower diagram
and the left factor. The right factor is determined by the product. -/
theorem subdiagramCount_fiber_eq_ncard_factorizations (n : ℕ) :
    Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} =
      Set.ncard {p : YoungDiagram × ℤ | ∃ y : ℤ, AdmissibleRowFactors p.1 n p.2 y} := by
  let f (ν : YoungDiagram) : YoungDiagram × ℤ :=
    (dropFirstRow (dropFirstRow ν), subdiagramCount (dropFirstRow ν))
  let T : Set YoungDiagram := {ν | subdiagramCount ν = n}
  let U : Set (YoungDiagram × ℤ) := {p | ∃ y : ℤ, AdmissibleRowFactors p.1 n p.2 y}
  have hinj : Set.InjOn f T := by
    intro μ hμ ν hν h
    have hd : dropFirstRow (dropFirstRow μ) = dropFirstRow (dropFirstRow ν) :=
      congrArg Prod.fst h
    have hc : subdiagramCount (dropFirstRow μ) = subdiagramCount (dropFirstRow ν) :=
      Int.ofNat_inj.mp (congrArg Prod.snd h)
    exact eq_of_dropFirstRow_eq_of_count_eq (eq_of_dropFirstRow_eq_of_count_eq hd hc) (hμ.trans hν.symm)
  have himage : f '' T = U := by
    ext p
    constructor
    · rintro ⟨ν, hν, rfl⟩
      let μ := dropFirstRow ν
      let σ := dropFirstRow μ
      let w := ν.rowLen 0
      let u := μ.rowLen 0
      let hu : σ.rowLen 0 ≤ u := dropFirstRow_fits μ
      let hw : u ≤ w := dropFirstRow_fits ν
      have eμ : prependRow u σ hu = μ := prepend_dropFirstRow rfl hu
      have eν : prependRow w μ hw = ν := prepend_dropFirstRow rfl hw
      have hC : (subdiagramCount μ : ℤ) + (firstRowSum σ : ℤ) =
          ((u : ℤ) + 1) * (subdiagramCount σ : ℤ) := by
        rw [← eμ]
        exact_mod_cast subdiagramCount_prependRow_add_firstRowSum σ hu
      let L : ℤ := subdiagramCount σ
      let S : ℤ := firstRowSum σ
      let x : ℤ := subdiagramCount μ
      let y : ℤ := (2 * ((w : ℤ) + 1) - (u : ℤ)) * L - S
      have hl : 0 < L := by dsimp [L]; exact_mod_cast count_pos σ
      change ∃ y : ℤ, AdmissibleRowFactors σ n x y
      refine ⟨y, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e : prependRow w (prependRow u σ hu) ((rowLen_prependRow _ _).le.trans hw) = ν :=
          (prependRow_congr _ hw eμ rfl).trans eν
        have he := (subdiagramCount_prependTwoRows_eq_iff_factorization σ hu hw n).mp
          (show subdiagramCount (prependRow w (prependRow u σ hu) _) = n by rw [e]; exact hν)
        rw [eμ] at he
        exact he.symm
      · exact ⟨(u : ℤ) + 1, hC.trans (mul_comm _ _)⟩
      · exact ⟨2 * ((w : ℤ) + 1) - (u : ℤ), by dsimp only [y]; ring⟩
      · have hle : (σ.rowLen 0 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
        exact (mul_le_mul_of_nonneg_right (add_le_add_left hle 1) hl.le).trans_eq hC.symm
      · have hh : (u : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw
        dsimp only [x, y, L, S]
        nlinarith only [hC, mul_nonneg hl.le (sub_nonneg.mpr hh)]
      · refine ⟨(w : ℤ) + 1, ?_⟩
        dsimp only [x, y, L, S]
        linear_combination hC
    · rintro ⟨y, hy⟩
      obtain ⟨u, w, hu, hw, hx, hc⟩ := exists_prependTwoRows_of_factorization hy
      refine ⟨prependRow w (prependRow u p.1 hu) ((rowLen_prependRow _ _).le.trans hw), hc, ?_⟩
      dsimp only [f]
      rw [dropFirstRow_prependRow, dropFirstRow_prependRow, hx]
  change T.ncard = U.ncard
  rw [← himage, hinj.ncard_image]

/-- At periods coprime to twice the count of the fixed rows, the variance congruence
is sufficient for a tail match. -/
theorem profileMatches_prependRow_iff_variance (R : ResidueProfile) (σ : YoungDiagram) {w : ℕ}
    (hw : σ.rowLen 0 ≤ w)
    (hcop : (subdiagramCount (prependRow w σ hw)).Coprime (2 * subdiagramCount σ)) :
    let μ := prependRow w σ hw
    profileMatches R μ ↔
      2 * (subdiagramCount σ : ℤ) * (R.value (subdiagramCount μ) : ℤ) ≡ rowVarianceNumerator σ
        [ZMOD (subdiagramCount μ : ℤ)] := by
  let μ := prependRow w σ hw
  have hvar := tailBase_prependRow_scaled_modEq σ hw
  change profileMatches R μ ↔
    2 * (subdiagramCount σ : ℤ) * (R.value (subdiagramCount μ) : ℤ) ≡ rowVarianceNumerator σ
      [ZMOD (subdiagramCount μ : ℤ)]
  constructor
  · intro hm
    have hn : tailBase μ ≡ R.value (subdiagramCount μ) [MOD subdiagramCount μ] :=
      hm.trans (Nat.mod_eq_of_lt (R.value_lt _ (count_pos μ))).symm
    exact ((Int.natCast_modEq_iff.mpr hn).mul_left _).symm.trans hvar
  · intro hm
    apply profileMatches_of_scaled_modEq R hcop
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using hvar
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm

/-- A profile agreeing with the scaled variance of a diagram at all periods prime to
twice its count matches infinitely many tails, provided its width sum is coprime to its
count. -/
theorem infinite_profile_matches_of_rowVariance (R : ResidueProfile) (σ : YoungDiagram)
    (hprimitive : (subdiagramCount σ).Coprime (firstRowSum σ))
    (hR : ∀ m : ℕ, 0 < m → m.Coprime (2 * subdiagramCount σ) →
      2 * (subdiagramCount σ : ℤ) * (R.value m : ℤ) ≡ rowVarianceNumerator σ [ZMOD (m : ℤ)]) :
    {μ | profileMatches R μ}.Infinite := by
  let L := subdiagramCount σ
  have hcop (w : ℕ) (hw : σ.rowLen 0 ≤ w) :
      (subdiagramCount (prependRow w σ hw)).Coprime L := by
    let M := subdiagramCount (prependRow w σ hw)
    have hsum : M + firstRowSum σ = (w + 1) * L :=
      subdiagramCount_prependRow_add_firstRowSum σ hw
    have hdiv : Nat.gcd M L ∣ firstRowSum σ := by
      rw [← Nat.add_sub_cancel_left M (firstRowSum σ), hsum]
      exact Nat.dvd_sub ((Nat.gcd_dvd_right M L).mul_left (w + 1)) (Nat.gcd_dvd_left M L)
    have he := Nat.dvd_gcd (Nat.gcd_dvd_right M L) hdiv
    change Nat.gcd L (firstRowSum σ) = 1 at hprimitive
    rw [hprimitive] at he
    exact Nat.dvd_one.mp he
  have hoddWidth (A : ℕ) (hA : σ.rowLen 0 ≤ A) :
      ∃ w : ℕ, A ≤ w ∧ ∃ hw : σ.rowLen 0 ≤ w, (subdiagramCount (prependRow w σ hw)).Coprime 2 := by
    let M := subdiagramCount (prependRow A σ hA)
    by_cases h : M.Coprime 2
    · exact ⟨A, le_rfl, hA, h⟩
    have hd : 2 ∣ M := by
      by_contra hh
      exact h ((Nat.prime_two.coprime_iff_not_dvd.mpr hh).symm)
    have hl : ¬ 2 ∣ L := fun hL => h ((hcop A hA).coprime_dvd_right hL)
    let hA' := hA.trans (Nat.le_succ _)
    refine ⟨A + 1, Nat.le_succ _, hA', (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm⟩
    rw [subdiagramCount_prependRow_add σ hA 1, one_mul]
    intro hd'
    change 2 ∣ M + L at hd'
    have he := Nat.dvd_sub hd' hd
    rw [Nat.add_sub_cancel_left] at he
    exact hl he
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image fun μ => μ.rowLen 0).bddAbove
  obtain ⟨w, hw, hσ, hodd⟩ := hoddWidth (B + σ.rowLen 0 + 1) (by omega)
  let μ := prependRow w σ hσ
  have hc : (subdiagramCount μ).Coprime (2 * L) :=
    Nat.coprime_mul_iff_right.mpr ⟨hodd, hcop w hσ⟩
  have hm : profileMatches R μ :=
    (profileMatches_prependRow_iff_variance R σ hσ hc).mpr (hR _ (count_pos μ) hc)
  have hle := hB (Set.mem_image_of_mem (fun μ : YoungDiagram => μ.rowLen 0) hm)
  change μ.rowLen 0 ≤ B at hle
  dsimp only [μ] at hle
  rw [rowLen_prependRow] at hle
  omega

end FirstRowVariance

section GeneralThreeRows

private theorem fromRows_prependRow (a : ℕ) (rows : List ℕ) (h : (fromRows rows).rowLen 0 ≤ a) :
    fromRows (a :: rows) = prependRow a (fromRows rows) h := by
  simp only [fromRows]
  congr 1
  exact capWidth_eq_self h

private theorem firstRowSum_prependRow_succ' (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    firstRowSum (prependRow (w + 1) μ (hw.trans (Nat.le_succ _))) =
      firstRowSum (prependRow w μ hw) + (w + 1) * subdiagramCount μ := by
  rw [firstRowSum_prependRow, firstRowSum_prependRow, Finset.sum_range_succ,
    capWidth_eq_self (hw.trans (Nat.le_succ _))]

private theorem two_rows_moments_int (b c : ℕ) (h : c ≤ b) :
    2 * (subdiagramCount (fromRows [b,c]) : ℤ) = ((c : ℤ) + 1) * (2 * (b : ℤ) - (c : ℤ) + 2) ∧
    6 * (firstRowSum (fromRows [b,c]) : ℤ) =
      ((c : ℤ) + 1) * (3 * (b : ℤ) * ((b : ℤ) + 1) - (c : ℤ) * ((c : ℤ) - 1)) := by
  have hlin : subdiagramCount (fromRows [c]) = c + 1 := by
    simpa [List.replicate_succ] using (rectangle_row_moments 1 c).1
  induction b, h using Nat.le_induction with
  | base =>
    have h1 := (rectangle_row_moments 2 c).1
    have h2 := (rectangle_row_moments 2 c).2
    simp only [List.replicate_succ, List.replicate_zero] at h1 h2
    have hchoose2 := Nat.choose_succ_right_eq (c + 2) 1
    have hchoose3 := Nat.choose_succ_right_eq (c + 2) 2
    rw [show c + 2 - 1 = c + 1 by omega, Nat.choose_one_right] at hchoose2
    rw [Nat.add_sub_cancel] at hchoose3
    have e2 : ((c + 2).choose 2 : ℤ) * 2 = ((c : ℤ) + 2) * ((c : ℤ) + 1) := by
      exact_mod_cast hchoose2
    have e3 : ((c + 2).choose 3 : ℤ) * 3 = ((c + 2).choose 2 : ℤ) * (c : ℤ) := by
      exact_mod_cast hchoose3
    rw [h1, h2]
    constructor
    · linear_combination e2
    · push_cast
      linear_combination 4 * e3 + (2 * (c : ℤ)) * e2
  | succ b hb ih =>
    let μ := fromRows [c]
    have hw : μ.rowLen 0 ≤ b := by simpa only [μ, rowLen_fromRows_cons] using hb
    have hw' : μ.rowLen 0 ≤ b + 1 := hw.trans (Nat.le_succ _)
    have hbshape : fromRows [b,c] = prependRow b μ hw := fromRows_prependRow b [c] hw
    have hbs : fromRows [b + 1,c] = prependRow (b+1) μ hw' := fromRows_prependRow (b+1) [c] hw'
    have hCount : (subdiagramCount (fromRows [b+1,c]) : ℤ) =
        (subdiagramCount (fromRows [b,c]) : ℤ) + ((c : ℤ) + 1) := by
      rw [hbs, hbshape, subdiagramCount_prependRow_add μ hw 1, one_mul]
      dsimp only [μ]
      rw [hlin]
      push_cast
      rfl
    have hSum : (firstRowSum (fromRows [b+1,c]) : ℤ) =
        (firstRowSum (fromRows [b,c]) : ℤ) + ((b : ℤ) + 1) * ((c : ℤ) + 1) := by
      rw [hbs, hbshape, firstRowSum_prependRow_succ' μ hw]
      dsimp only [μ]
      rw [hlin]
      push_cast
      rfl
    obtain ⟨hC, hS⟩ := ih
    constructor
    · push_cast
      linear_combination 2 * hCount + hC
    · push_cast
      linear_combination 6 * hSum + hS

private theorem three_rows_count_scaled_int {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    6 * (subdiagramCount (fromRows [a,b,c]) : ℤ) =
      ((c : ℤ) + 1) * (3 * ((a : ℤ) + 1) * (2 * (b : ℤ) - (c : ℤ) + 2) -
        3 * (b : ℤ) * ((b : ℤ) + 1) + (c : ℤ) * ((c : ℤ) - 1)) := by
  let μ := fromRows [b,c]
  have hw : μ.rowLen 0 ≤ a := by simpa only [μ, rowLen_fromRows_cons] using hab
  have hshape : fromRows [a,b,c] = prependRow a μ hw := fromRows_prependRow a [b,c] hw
  have hh : (subdiagramCount (fromRows [a,b,c]) : ℤ) + (firstRowSum μ : ℤ) =
      ((a : ℤ) + 1) * (subdiagramCount μ : ℤ) := by
    rw [hshape]
    exact_mod_cast subdiagramCount_prependRow_add_firstRowSum μ hw
  obtain ⟨hC, hS⟩ := two_rows_moments_int b c hbc
  change 2 * (subdiagramCount μ : ℤ) = ((c : ℤ) + 1) * (2 * (b : ℤ) - (c : ℤ) + 2) at hC
  change 6 * (firstRowSum μ : ℤ) =
    ((c : ℤ) + 1) * (3 * (b : ℤ) * ((b : ℤ) + 1) - (c : ℤ) * ((c : ℤ) - 1)) at hS
  linear_combination 6 * hh + 3 * ((a : ℤ) + 1) * hC - hS

/-- The count of a three-row Young diagram with arbitrary bottom row, written as a
factorization after subtracting a constant depending only on that bottom row. -/
theorem subdiagramCount_three_rows_factorization {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    let v : ℤ := 2 * (b : ℤ) - (c : ℤ) + 2
    24 * (subdiagramCount (fromRows [a,b,c]) : ℤ) - ((c : ℤ) + 1) * (c : ℤ) * ((c : ℤ) + 2) =
      ((c : ℤ) + 1) * v * (12 * (a : ℤ) - 3 * v - 6 * (c : ℤ) + 18) := by
  dsimp
  linear_combination 4 * three_rows_count_scaled_int hab hbc

private theorem thirdRow_succ_dvd_six_mul_count {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    c + 1 ∣ 6 * subdiagramCount (fromRows [a,b,c]) := by
  apply Int.natCast_dvd_natCast.mp
  push_cast
  rw [three_rows_count_scaled_int hab hbc]
  exact dvd_mul_right _ _

/-- A diagram with three row bounds and a prime count has at most four possible
bottom-row lengths, including zero for a shorter diagram. -/
theorem thirdRow_cases_of_prime_count {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (hp : (subdiagramCount (fromRows [a,b,c])).Prime) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 5 := by
  by_cases hz : c = 0
  · exact Or.inl hz
  let μ := fromRows [b,c]
  have hw : μ.rowLen 0 ≤ a := by simpa only [μ, rowLen_fromRows_cons] using hab
  have hshape : fromRows [a,b,c] = prependRow a μ hw := fromRows_prependRow a [b,c] hw
  have hC : subdiagramCount μ ≤ subdiagramCount (fromRows [a,b,c]) := by
    have h := subdiagramCount_prependRow_add_firstRowSum μ hw
    rw [← hshape] at h
    have hs := (firstRowSum_le_width_mul_count μ).trans (Nat.mul_le_mul_right _ hw)
    have ha : (a + 1) * subdiagramCount μ = a * subdiagramCount μ + subdiagramCount μ := by ring
    omega
  have he : c + 1 < subdiagramCount μ := by
    have h := (two_rows_moments_int b c hbc).1
    change 2 * (subdiagramCount μ : ℤ) = ((c : ℤ) + 1) * (2 * (b : ℤ) - (c : ℤ) + 2) at h
    have hb' : (c : ℤ) ≤ (b : ℤ) := by exact_mod_cast hbc
    have hc' : 0 < (c : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hh : (c : ℤ) + 1 < (subdiagramCount μ : ℤ) := by
      nlinarith only [h, mul_pos (show 0 < (c : ℤ) + 1 by omega)
        (show 0 < 2 * (b : ℤ) - (c : ℤ) by omega)]
    exact_mod_cast hh
  have hlt := he.trans_le hC
  have hcop : (c + 1).Coprime (subdiagramCount (fromRows [a,b,c])) :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h))).symm
  have hd := hcop.dvd_of_dvd_mul_right (thirdRow_succ_dvd_six_mul_count hab hbc)
  have hl := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hc5 : c ≤ 5 := by omega
  interval_cases c <;> simp_all

end GeneralThreeRows

section UniformDensity

private theorem exists_large_prime_reciprocal_sum (B : ℕ) (M : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ B ≤ p) ∧ M < ∑ p ∈ P, (p : ℝ)⁻¹ := by
  classical
  let f : ℕ → ℝ := fun p => if p.Prime ∧ B ≤ p then (p : ℝ)⁻¹ else 0
  have hn : ¬ Summable f := by
    intro hs
    let g : ℕ → ℝ := fun p => if p.Prime ∧ p < B then (p : ℝ)⁻¹ else 0
    have hg : Summable g := by
      apply summable_of_ne_finset_zero (s := Finset.range B)
      intro p hp
      have hnB : ¬ p < B := fun h => hp (Finset.mem_range.mpr h)
      simp [g, hnB]
    apply not_summable_one_div_on_primes
    convert hs.add hg using 1
    ext p
    by_cases hp : p.Prime
    · by_cases hb : p < B
      · simp [f, g, Set.indicator_of_mem, hp, hb, not_le_of_gt hb, one_div]
      · simp [f, g, Set.indicator_of_mem, hp, hb, Nat.le_of_not_gt hb, one_div]
    · simp [f, g, Set.indicator_of_notMem, hp]
  by_contra! h
  apply hn
  apply summable_of_sum_le (c := M)
  · intro p
    dsimp [f]
    split <;> positivity
  · intro P
    specialize h (P.filter fun p => p.Prime ∧ B ≤ p) fun p hp => (Finset.mem_filter.mp hp).2
    rw [Finset.sum_filter] at h
    exact h

private theorem prod_one_sub_inv_mul_one_add_sum_le_one (P : Finset ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * (1 + ∑ p ∈ P, (p : ℝ)⁻¹) ≤ 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hP p (Finset.mem_insert_self _ _)
    have hx : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hx1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    let t := ∑ q ∈ P, (q : ℝ)⁻¹
    have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => by positivity
    let z := ∏ q ∈ P, (1 - (q : ℝ)⁻¹)
    have hz : 0 ≤ z := by
      apply Finset.prod_nonneg
      intro q hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hP q (Finset.mem_insert_of_mem hq)
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1)
    have hinner := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    change ((1 - (p : ℝ)⁻¹) * z) * (1 + ((p : ℝ)⁻¹ + t)) ≤ 1
    have hh : (1 - (p : ℝ)⁻¹) * (1 + ((p : ℝ)⁻¹ + t)) ≤ 1 + t := by
      nlinarith only [sq_nonneg ((p : ℝ)⁻¹), mul_nonneg hx ht]
    calc
      _ = z * ((1 - (p : ℝ)⁻¹) * (1 + ((p : ℝ)⁻¹ + t))) := by ring
      _ ≤ z * (1 + t) := mul_le_mul_of_nonneg_left hh hz
      _ ≤ _ := hinner

private theorem exists_prime_block_totient_small (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p.Prime ∧ max B 3 ≤ p) ∧
      ((∏ p ∈ P, p).totient : ℝ) ≤ δ * (∏ p ∈ P, (p : ℕ)) := by
  obtain ⟨P, hP, hsum⟩ := exists_large_prime_reciprocal_sum (max B 3) δ⁻¹
  let D := ∏ p ∈ P, p
  have hpos : 0 < (D : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hne : P.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.sum_empty] at hsum
    exact (not_lt_of_ge (inv_nonneg.mpr hδ.le)) hsum
  refine ⟨P, hne, hP, ?_⟩
  have hprod := prod_one_sub_inv_mul_one_add_sum_le_one P (fun p hp => (hP p hp).1.one_lt.le)
  have hone : 1 < δ * (1 + ∑ p ∈ P, (p : ℝ)⁻¹) := by
    have ht := mul_lt_mul_of_pos_left hsum hδ
    rw [mul_inv_cancel₀ hδ.ne'] at ht
    nlinarith
  have hl : 0 < 1 + ∑ p ∈ P, (p : ℝ)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => by positivity)
  have hle : (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ≤ δ := by
    apply (mul_le_mul_iff_left₀ hl).mp
    exact hprod.trans hone.le
  have htot : (D.totient : ℝ) = (D : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
    have hh := Nat.totient_eq_mul_prod_factors D
    rw [show D.primeFactors = P from Nat.primeFactors_prod (fun p hp => (hP p hp).1)] at hh
    have hc := congrArg (fun q : ℚ => (q : ℝ)) hh
    push_cast at hc
    exact hc
  change (D.totient : ℝ) ≤ δ * (D : ℝ)
  rw [htot, mul_comm δ]
  exact mul_le_mul_of_nonneg_left hle hpos.le

private theorem exists_disjoint_prime_blocks (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Finset ℕ), S.card = k ∧ (S : Set (Finset ℕ)).Pairwise Disjoint ∧
      ∀ P ∈ S, (∀ p ∈ P, p.Prime ∧ 3 ≤ p) ∧
        ((∏ p ∈ P, p).totient : ℝ) ≤ δ * (∏ p ∈ P, (p : ℕ)) := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨S, hk, hdis, hS⟩ := ih
    let B := (S.biUnion id).sup id + 1
    obtain ⟨P, hne, hP, hr⟩ := exists_prime_block_totient_small B hδ
    have hsep (Q : Finset ℕ) (hQ : Q ∈ S) : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro p hp hq
      have hm : p ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨Q, hQ, hq⟩
      have hle : p ≤ (S.biUnion id).sup id := Finset.le_sup (f := id) hm
      exact (not_le_of_gt (show p < B by omega)) ((le_max_left _ _).trans (hP p hp).2)
    have hnot : P ∉ S := by
      intro h
      obtain ⟨p, hp⟩ := hne
      exact Finset.disjoint_left.mp (hsep _ h) hp hp
    refine ⟨insert P S, by rw [Finset.card_insert_of_notMem hnot, hk], ?_, ?_⟩
    · intro A hA C hC hne'
      simp only [Finset.mem_coe, Finset.mem_insert] at hA hC
      rcases hA with rfl | hA
      · rcases hC with rfl | hC
        · exact (hne' rfl).elim
        · exact hsep _ hC
      · rcases hC with rfl | hC
        · exact (hsep _ hA).symm
        · exact hdis hA hC hne'
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨fun p hp => ⟨(hP p hp).1, (le_max_right _ _).trans (hP p hp).2⟩, hr⟩
      · exact hS _ hQ

private theorem exists_tailMatches_of_prime_dvd {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : p ∣ n) : ∃ μ : YoungDiagram, subdiagramCount μ = p ∧ tailMatches μ n := by
  let w := p - 1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have he : w + 1 = p := by dsimp [w]; omega
  let μ := hookDiagram w 0 hw
  obtain ⟨hC, hS⟩ := hookDiagram_moments w 0 hw
  have hC' : subdiagramCount μ = p := by
    change subdiagramCount (hookDiagram w 0 hw) = p
    simpa only [zero_add, mul_one, Nat.add_comm 1 w, he] using hC
  have h2 : p ∣ 2 * firstRowSum μ := by
    change p ∣ 2 * firstRowSum (hookDiagram w 0 hw)
    rw [hS, he]
    exact dvd_mul_left _ _
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h)
  exact ⟨μ, hC', (tailMatches_iff_dvd_add_firstRowSum _ _).mpr
    (hC' ▸ dvd_add hd (hc.dvd_of_dvd_mul_left h2))⟩

private theorem coprime_interval_count_le {d A L : ℕ} {δ : ℝ}
    (hd : 0 < d) (hL : d ≤ L) (hδ : 0 ≤ δ) (ht : (d.totient : ℝ) ≤ δ * d) :
    (((Finset.Ico A (A + L)).filter (d.Coprime ·)).card : ℝ) ≤ 2 * δ * L := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hL' : (d : ℝ) ≤ L := by exact_mod_cast hL
  have hle := Nat.Ico_filter_coprime_le A L hd.ne'
  have hfactor : ((L / d : ℕ) : ℝ) + 1 ≤ 2 * ((L : ℝ) / d) := by
    have hdiv : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / d := Nat.cast_div_le
    have hone : 1 ≤ (L : ℝ) / d := (le_div_iff₀ hd').mpr (by rwa [one_mul])
    linarith
  calc
    _ ≤ (d.totient : ℝ) * (((L / d : ℕ) : ℝ) + 1) := by exact_mod_cast hle
    _ ≤ (δ * (d : ℝ)) * (2 * ((L : ℝ) / d)) := by
      exact mul_le_mul ht hfactor (by positivity) (mul_nonneg hδ hd'.le)
    _ = _ := by field_simp

private theorem small_fiber_count_le_on_long_intervals_of_start (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ L₀ : ℕ, ∀ A L : ℕ, A₀ ≤ A → L₀ ≤ L →
      (((Finset.Ico A (A + L)).filter
        (fun n => Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k)).card : ℝ) ≤ ε * L := by
  classical
  let δ := ε / (2 * ((k : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S, hS, hdis, hprime⟩ := exists_disjoint_prime_blocks (k + 1) hδ
  let d (P : Finset ℕ) : ℕ := ∏ p ∈ P, p
  let primes := S.biUnion id
  let tails := primes.biUnion fun p => (subdiagramCount_fiber_finite p).toFinset
  refine ⟨tails.sup tailBase, S.sup d, ?_⟩
  intro A L hA hL
  let good (n : ℕ) : Finset YoungDiagram := tails.filter fun μ => tailMatches μ n
  have hgood (n : ℕ) (hn : A ≤ n) (hall : ∀ P ∈ S, ¬ (d P).Coprime n) :
      k ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
    have hex (P : {P // P ∈ S}) : ∃ μ : YoungDiagram,
        μ ∈ good n ∧ subdiagramCount μ ∈ P.val := by
      have hh := hall P P.property
      change ¬ (∏ p ∈ P.val, p).Coprime n at hh
      rw [Nat.coprime_prod_left_iff] at hh
      have hex' : ∃ p ∈ P.val, ¬ p.Coprime n := by
        by_contra hnone
        exact hh (fun p hp => Classical.byContradiction fun h => hnone ⟨p, hp, h⟩)
      obtain ⟨p, hp, hpn⟩ := hex'
      obtain ⟨pp, hp3⟩ := (hprime P P.property).1 p hp
      have hpd : p ∣ n := by
        by_contra h
        exact hpn (pp.coprime_iff_not_dvd.mpr h)
      obtain ⟨μ, he, hm⟩ := exists_tailMatches_of_prime_dvd pp hp3 hpd
      have hP' : p ∈ primes := Finset.mem_biUnion.mpr ⟨P.val, P.property, hp⟩
      have hμ : μ ∈ tails := Finset.mem_biUnion.mpr ⟨p, hP',
        (Set.Finite.mem_toFinset _).mpr he⟩
      exact ⟨μ, Finset.mem_filter.mpr ⟨hμ, hm⟩, he ▸ hp⟩
    choose f hf using hex
    let g (P : {P // P ∈ S}) : {μ // μ ∈ good n} := ⟨f P, (hf P).1⟩
    have hg : Function.Injective g := by
      intro P Q h
      have he : f P = f Q := congrArg Subtype.val h
      apply Subtype.ext
      by_contra hne
      have hd := hdis (show P.val ∈ (S : Set (Finset ℕ)) from P.property)
        (show Q.val ∈ (S : Set (Finset ℕ)) from Q.property) hne
      exact Finset.disjoint_left.mp hd (hf P).2 (he.symm ▸ (hf Q).2)
    have hcard : S.card ≤ (good n).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
    have hcount := twice_ncard_matching_tails_le tails (hA.trans hn)
    have he : {μ | μ ∈ tails ∧ tailMatches μ n} = (good n : Set YoungDiagram) := by
      ext μ
      simp [good]
    rw [he, Set.ncard_coe_finset] at hcount
    omega
  let small : Finset ℕ := (Finset.Ico A (A + L)).filter fun n =>
    Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k
  let missed (P : Finset ℕ) := (Finset.Ico A (A + L)).filter ((d P).Coprime ·)
  have hsub : small ⊆ S.biUnion missed := by
    intro n hn
    obtain ⟨hnI, hnk⟩ := Finset.mem_filter.mp hn
    have hnA := (Finset.mem_Ico.mp hnI).1
    by_contra hnone
    apply (not_le_of_gt hnk) (hgood n hnA ?_)
    intro P hP hc
    exact hnone (Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨hnI, hc⟩⟩)
  have hcard (P : Finset ℕ) (hP : P ∈ S) : ((missed P).card : ℝ) ≤ 2 * δ * L := by
    have hd : 0 < d P := Finset.prod_pos fun p hp => ((hprime _ hP).1 p hp).1.pos
    exact coprime_interval_count_le hd ((Finset.le_sup (f := d) hP).trans hL)
      hδ.le (hprime _ hP).2
  change (small.card : ℝ) ≤ _
  calc
    _ ≤ ((S.biUnion missed).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ P ∈ S, ((missed P).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ S, (2 * δ * L : ℝ) := Finset.sum_le_sum hcard
    _ = ε * L := by
      simp only [Finset.sum_const, nsmul_eq_mul, hS, Nat.cast_add, Nat.cast_one, δ]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp

/-- The inputs at which the multiplicity is below a fixed threshold have upper
Banach density zero. The bound is uniform in the starting point of the interval. -/
theorem small_fiber_count_le_on_long_intervals (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ A L : ℕ, L₀ ≤ L →
      (((Finset.Ico A (A + L)).filter
        (fun n => Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k)).card : ℝ) ≤ ε * L := by
  classical
  obtain ⟨A₀, L₀, h⟩ := small_fiber_count_le_on_long_intervals_of_start k (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (A₀ : ℝ) / ε)
  refine ⟨max L₀ N, fun A L hL => ?_⟩
  let A' := max A A₀
  let small (B : ℕ) := (Finset.Ico B (B + L)).filter
    fun n => Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k
  have hsub : small A ⊆ (Finset.range A₀) ∪ small A' := by
    intro n hn
    obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hup⟩ := Finset.mem_Ico.mp hi
    by_cases hn₀ : n < A₀
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hn₀)
    · have hA' : A' ≤ n := max_le hlo (Nat.le_of_not_gt hn₀)
      have hu : n < A' + L := hup.trans_le (Nat.add_le_add_right (le_max_left _ _) _)
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hA', hu⟩, hs⟩)
  have hb : (A₀ : ℝ) ≤ (ε / 2) * (L : ℝ) := by
    have hNL : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_max_right L₀ N).trans hL
    have he := (div_le_iff₀ hε).mp (hN.trans hNL)
    nlinarith
  have hsmall : ((small A').card : ℝ) ≤ (ε / 2) * (L : ℝ) :=
    h _ _ (le_max_right _ _) ((le_max_left _ _).trans hL)
  have hc : (small A).card ≤ A₀ + (small A').card := by
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le (Finset.range A₀) (small A'))
    simpa only [Finset.card_range] using hh
  change ((small A).card : ℝ) ≤ _
  calc
    _ ≤ (A₀ : ℝ) + ((small A').card : ℝ) := by exact_mod_cast hc
    _ ≤ (ε / 2) * (L : ℝ) + (ε / 2) * (L : ℝ) := add_le_add hb hsmall
    _ = _ := by ring

end UniformDensity

section PrimeAbelDensity

private abbrev ConsecutiveUnits (q : ℕ) :=
  {a : ZMod q // IsUnit a ∧ IsUnit (a - 1)}

private theorem consecutiveUnits_card_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card (ConsecutiveUnits (m*n)) =
      Nat.card (ConsecutiveUnits m) * Nat.card (ConsecutiveUnits n) := by
  let e := ZMod.chineseRemainder h
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (e.toEquiv.subtypeEquiv
    (q := fun a : ZMod m × ZMod n => (IsUnit a.1 ∧ IsUnit (a.1-1)) ∧
      (IsUnit a.2 ∧ IsUnit (a.2-1))) ?_).trans (Equiv.subtypeProdEquivProd
        (p := fun a : ZMod m => IsUnit a ∧ IsUnit (a-1))
        (q := fun a : ZMod n => IsUnit a ∧ IsUnit (a-1)))
  intro a
  change IsUnit a ∧ IsUnit (a - 1) ↔ (IsUnit (e a).1 ∧ IsUnit ((e a).1-1)) ∧
    (IsUnit (e a).2 ∧ IsUnit ((e a).2-1))
  rw [← isUnit_map_iff e a, ← isUnit_map_iff e (a-1), map_sub, map_one,
    Prod.isUnit_iff, Prod.isUnit_iff]
  exact and_and_and_comm

private theorem consecutiveUnits_card_prime {p : ℕ} (hp : p.Prime) :
    Nat.card (ConsecutiveUnits p) = p-2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have e : ConsecutiveUnits p ≃ {a : ZMod p // a ∉ ({0,1} : Finset (ZMod p))} := by
    apply Equiv.subtypeEquivRight
    intro a
    simp only [isUnit_iff_ne_zero, sub_ne_zero, Finset.mem_insert, Finset.mem_singleton, not_or]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card]
  congr
  exact (Fintype.card_coe ({0,1} : Finset (ZMod p))).trans (by simp [zero_ne_one])

private theorem consecutiveUnits_ratio_le {P : Finset ℕ} (h : ∀ p ∈ P, p.Prime) :
    let D := ∏ p ∈ P, p
    (Nat.card (ConsecutiveUnits D) : ℝ) / D.totient ≤ (D.totient : ℝ) / D := by
  let D := ∏ p ∈ P, p
  have hprod : Nat.card (ConsecutiveUnits D) = ∏ p ∈ P, (p-2) ∧
      D.totient = ∏ p ∈ P, (p-1) := by
    dsimp only [D]
    induction P using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty, Nat.totient_one]
      refine ⟨?_, rfl⟩
      exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩,
        ⟨⟨0, by simp [Subsingleton.elim (0 : ZMod 1) 1]⟩⟩⟩
    | @insert p P hp ih =>
      have hP : ∀ q ∈ P, q.Prime := fun q hq => h q (Finset.mem_insert_of_mem hq)
      have hprime := h p (Finset.mem_insert_self _ _)
      have hcop : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
        (hprime.coprime_iff_not_dvd).mpr fun hd =>
          ((Nat.dvd_prime (hP q hq)).mp hd).elim hprime.ne_one (fun he => hp (he ▸ hq)))
      obtain ⟨h₁,h₂⟩ := ih hP
      simp only [Finset.prod_insert hp, consecutiveUnits_card_mul hcop, Nat.totient_mul hcop,
        consecutiveUnits_card_prime hprime, Nat.totient_prime hprime, h₁,h₂, true_and]
  change (Nat.card (ConsecutiveUnits D) : ℝ) / D.totient ≤ (D.totient : ℝ) / D
  rw [hprod.1, hprod.2, show D = ∏ p ∈ P, p from rfl]
  push_cast
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod (fun p hp => by positivity) (fun p hp => ?_)
  have hpp : 2 ≤ p := (h p hp).two_le
  have hp0 : (0:ℝ) < p := by exact_mod_cast (h p hp).pos
  have hp1 : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (h p hp).one_lt)
  rw [Nat.cast_sub hpp, Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  field_simp
  nlinarith


open Filter ArithmeticFunction
open scoped Topology

private theorem residueClass_abel_limit {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    Tendsto (fun s : ℝ => (s-1) * ∑' n, vonMangoldt.residueClass a n / (n:ℝ)^s)
      (𝓝[>] (1:ℝ)) (𝓝 ((q.totient:ℝ)⁻¹)) := by
  open Complex LSeries vonMangoldt in
  have hseries {s : ℝ} (hs : 1 < s) :
      ∑' n, residueClass a n / (n:ℝ)^s =
        (LFunctionResidueClassAux a s).re + (q.totient:ℝ)⁻¹ / (s-1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hs,
      eqOn_LFunctionResidueClassAux ha (Set.mem_ofPred.mpr (ofReal_re s ▸ hs)),
      sub_add_cancel, LSeries, term]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · simp [hn]
    · rfl
  let F (s : ℝ) := (vonMangoldt.LFunctionResidueClassAux a s).re
  have hcont : ContinuousOn F (Set.Ici 1) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ)
      (vonMangoldt.continuousOn_LFunctionResidueClassAux a) (fun ⦃x⦄ _ => trivial)
      |>.comp Complex.continuous_ofReal.continuousOn (fun _ hs => by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using (show (1:ℝ) ≤ _ from hs))
  have hF := (hcont 1 (by simp)).mono Set.Ioi_subset_Ici_self
  have hzero : Tendsto (fun s : ℝ => s-1) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => s-1) := continuous_id.sub continuous_const
    simpa only [sub_self] using
      tendsto_nhdsWithin_of_tendsto_nhds (h.continuousAt (x := (1:ℝ))).tendsto
  have hlim := (hzero.mul hF).add (tendsto_const_nhds (x := (q.totient:ℝ)⁻¹)
    (f := 𝓝[>] (1:ℝ)))
  rw [zero_mul, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hs
  rw [hseries hs, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs.ne')]

private theorem summable_mangoldt_by_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => vonMangoldt n / (n:ℝ)^s) := by
  have h := LSeries.summable_real_of_abscissaOfAbsConv_lt
    ((vonMangoldt.abscissaOfAbsConv_residueClass_le_one (0:ZMod 1)).trans_lt (by exact_mod_cast hs))
  convert h using 1
  ext n
  simp [vonMangoldt.residueClass, Subsingleton.elim (n:ZMod 1) 0]

private theorem finite_exception_abel_limit (B : ℕ) :
    Tendsto (fun s : ℝ => (s-1) * ∑ n ∈ Finset.range B, vonMangoldt n / (n:ℝ)^s)
      (𝓝[>] (1:ℝ)) (𝓝 0) := by
  have hterm (n : ℕ) : Continuous (fun s : ℝ => vonMangoldt n / (n:ℝ)^s) := by
    by_cases hn : n = 0
    · subst n
      simpa using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact continuous_const.div (Real.continuous_const_rpow (ne_of_gt hn')) (fun _ => ne_of_gt (Real.rpow_pos_of_pos hn' _))
  have h : Continuous (fun s : ℝ => (s-1) * ∑ n ∈ Finset.range B, vonMangoldt n / (n:ℝ)^s) :=
    (continuous_id.sub continuous_const).mul (continuous_finsetSum _ fun n _ => hterm n)
  simpa only [sub_self, zero_mul] using
    tendsto_nhdsWithin_of_tendsto_nhds (h.continuousAt (x := (1:ℝ))).tendsto


private theorem small_prime_fiber_in_consecutiveUnit_class (k : ℕ)
    (S : Finset (Finset ℕ)) (hS : S.card = k)
    (hdis : (S : Set (Finset ℕ)).Pairwise Disjoint)
    (hprime : ∀ P ∈ S, ∀ p ∈ P, p.Prime ∧ 3 ≤ p) :
    ∃ B : ℕ, ∀ n ≥ B, n.Prime → Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k →
      ∃ P ∈ S, let D := ∏ p ∈ P, p
        IsUnit (n : ZMod D) ∧ IsUnit ((n : ZMod D)-1) := by
  classical
  let D (P : Finset ℕ) := ∏ p ∈ P, p
  let column (p : ℕ) := hookDiagram 1 (p-2) (by decide)
  let tails := (S.biUnion id).image column
  refine ⟨max (tails.sup tailBase) (S.sup D+2),?_⟩
  intro n hn hpn hbad
  have hn2 : 2 ≤ n := hpn.two_le
  by_contra! he
  have hmatch (P : {P // P ∈ S}) :
      ∃ μ ∈ tails, tailMatches μ n ∧ subdiagramCount μ ∈ P.val := by
    let q := D P.val
    have hq : 0 < q := Finset.prod_pos (fun p hp => (hprime _ P.property p hp).1.pos)
    have hlt : q < n := by
      have hle := Finset.le_sup (f := D) P.property
      have hn' := (le_max_right (tails.sup tailBase) (S.sup D+2)).trans hn
      omega
    have hcop : n.Coprime q := hpn.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hq h))
    have hunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have hcast : ((n-1:ℕ):ZMod q) = (n:ZMod q)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    have hbad' : ¬(n-1).Coprime q := by
      intro hh
      exact he P.val P.property ⟨hunit,hcast ▸ (ZMod.isUnit_iff_coprime _ _).mpr hh⟩
    obtain ⟨p,hp,hdiv⟩ : ∃ p ∈ P.val, p ∣ n-1 := by
      by_contra! hnone
      apply hbad'
      exact Nat.coprime_prod_right_iff.mpr fun p hp =>
        ((hprime _ P.property p hp).1.coprime_iff_not_dvd.mpr (hnone p hp)).symm
    have h3 := (hprime _ P.property p hp).2
    obtain ⟨hc,hrow⟩ := hookDiagram_moments 1 (p-2) (by decide)
    have hc' : subdiagramCount (column p) = p := by
      dsimp only [column]
      rw [hc]
      omega
    have ht : tailMatches (column p) n := by
      rw [tailMatches_iff_dvd_add_firstRowSum,hc']
      have hsum : firstRowSum (column p) = p-1 := by
        dsimp only [column]
        simp only [Nat.mul_one, Nat.reduceAdd] at hrow
        omega
      rw [hsum,show n+(p-1) = (n-1)+p by omega]
      exact Nat.dvd_add hdiv dvd_rfl
    refine ⟨column p,Finset.mem_image.mpr ⟨p,?_,rfl⟩,ht,hc'.symm ▸ hp⟩
    exact Finset.mem_biUnion.mpr ⟨P.val,P.property,hp⟩
  choose μ hμ using hmatch
  let V : Set YoungDiagram := {τ | τ ∈ tails ∧ tailMatches τ n}
  have hV : V ⊆ (tails : Set YoungDiagram) := fun _ h => h.1
  let : Finite V := (tails.finite_toSet.subset hV).to_subtype
  let g (P : {P // P ∈ S}) : V :=
    ⟨μ P,(hμ P).1,(hμ P).2.1⟩
  have hinj : Function.Injective g := by
    intro P Q h
    apply Subtype.ext
    by_contra hne
    have heq : μ P = μ Q := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (hdis P.property Q.property hne)
      (hμ P).2.2 (heq.symm ▸ (hμ Q).2.2)
  have hcard := Nat.card_le_card_of_injective g hinj
  have hS' : Nat.card (↥S) = k := by rw [Nat.card_eq_fintype_card,Fintype.card_coe,hS]
  rw [hS',Nat.card_coe_set_eq] at hcard
  have hle := twice_ncard_matching_tails_le tails ((le_max_left _ _).trans hn)
  change k ≤ Set.ncard {τ | τ ∈ tails ∧ tailMatches τ n} at hcard
  exact (not_le_of_gt hbad) (hcard.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans hle))


/-- For every multiplicity bound, the prime inputs below that bound have zero
normalized Abel weight, with weight `log(n) / n^s` as `s` decreases to one. -/
theorem tendsto_small_prime_fiber_abel_weight (k : ℕ) :
    Tendsto (fun s : ℝ => (s-1) * ∑' n : ℕ, if n.Prime ∧
        Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k then
        Real.log (n:ℝ) / (n:ℝ)^s else 0) (𝓝[>] (1:ℝ)) (𝓝 0) := by
  classical
  let bad (n : ℕ) := n.Prime ∧ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k
  let W (s : ℝ) (n : ℕ) := vonMangoldt n / (n:ℝ)^s
  let G (s : ℝ) (n : ℕ) := if bad n then W s n else 0
  suffices h : Tendsto (fun s : ℝ => (s-1) * ∑' n : ℕ, G s n) (𝓝[>] (1:ℝ)) (𝓝 0) by
    convert h using 3
    refine tsum_congr fun n => ?_
    dsimp only [G,W]
    by_cases hn : bad n
    · have hp := vonMangoldt_apply_prime hn.1
      rw [if_pos hn,if_pos hn,hp]
    · rw [if_neg hn,if_neg hn]
  apply tendsto_order.mpr
  have hW0 (s : ℝ) (n : ℕ) : 0 ≤ W s n := div_nonneg vonMangoldt_nonneg (by positivity)
  have hG0 (s : ℝ) (n : ℕ) : 0 ≤ G s n := by
    dsimp only [G]
    split_ifs <;> first | exact hW0 _ _ | exact le_rfl
  have hdom (s : ℝ) (n : ℕ) : G s n ≤ W s n := by
    dsimp only [G]
    split_ifs <;> first | exact hW0 _ _ | exact le_rfl
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hs
    exact ha.trans_le (mul_nonneg (sub_nonneg.mpr hs.le) (tsum_nonneg (hG0 s)))
  intro ε hε
  let δ := ε/(2*(k+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S,hS,hdis,hprime⟩ := exists_disjoint_prime_blocks (k+1) hδ
  obtain ⟨B,hB⟩ := small_prime_fiber_in_consecutiveUnit_class (k+1) S hS hdis
    (fun P hP => (hprime P hP).1)
  let J := {P // P ∈ S}
  let D (P : J) := ∏ p ∈ P.val, p
  let (P : J) : NeZero (D P) :=
    ⟨(Finset.prod_pos (fun p hp => ((hprime P.val P.property).1 p hp).1.pos)).ne'⟩
  let T (P : J) : Finset (ZMod (D P)) :=
    Finset.univ.filter fun a => IsUnit a ∧ IsUnit (a-1)
  let U (s : ℝ) (P : J) (a : ZMod (D P)) (n : ℕ) :=
    vonMangoldt.residueClass a n / (n:ℝ)^s
  let A (s : ℝ) (P : J) := ∑ a ∈ T P, (s-1) * ∑' n, U s P a n
  let E (s : ℝ) (n : ℕ) := if n ∈ Finset.range B then W s n else 0
  have hlimit (P : J) : Tendsto (fun s => A s P) (𝓝[>] (1:ℝ))
      (𝓝 ((T P).card / ((D P).totient : ℝ))) := by
    have ht := tendsto_finsetSum (T P) (fun a ha =>
      residueClass_abel_limit (Finset.mem_filter.mp ha).2.1)
    simpa only [A,U,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv] using ht
  have hsumlimit := (finite_exception_abel_limit B).add
    (tendsto_finsetSum Finset.univ (fun P _ => hlimit P))
  rw [zero_add] at hsumlimit
  have hlimsmall : (∑ P : J, (T P).card / ((D P).totient : ℝ)) < ε := by
    have hpiece (P : J) : ((T P).card:ℝ) / (D P).totient ≤ δ := by
      have hcard : (T P).card = Nat.card (ConsecutiveUnits (D P)) := by
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      rw [hcard]
      apply (consecutiveUnits_ratio_le (fun p hp => ((hprime P.val P.property).1 p hp).1)).trans
      apply (div_le_iff₀ (by exact_mod_cast NeZero.pos (D P))).mpr
      exact (hprime P.val P.property).2
    calc
      _ ≤ ∑ _P : J, δ := Finset.sum_le_sum fun P _ => hpiece P
      _ = ε/2 := by
        have hne : (k:ℝ)+1 ≠ 0 := by positivity
        have hJ : Fintype.card J = k+1 := (Fintype.card_coe S).trans hS
        simp only [Finset.sum_const,Finset.card_univ,hJ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,δ]
        field_simp
      _ < ε := by linarith
  filter_upwards [(tendsto_order.mp hsumlimit).2 ε hlimsmall,
    self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hsmall hs
  have hE : Summable (E s) := summable_of_ne_finset_zero (s := Finset.range B)
    (fun n hn => if_neg hn)
  have hU0 (P : J) (a : ZMod (D P)) (n : ℕ) : 0 ≤ U s P a n :=
    div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity)
  have hU (P : J) (a : ZMod (D P)) : Summable (U s P a) :=
    (summable_mangoldt_by_rpow hs).of_nonneg_of_le (hU0 P a) (fun n =>
      div_le_div_of_nonneg_right (vonMangoldt.residueClass_le a n) (by positivity))
  have hP (P : J) : Summable (fun n => ∑ a ∈ T P, U s P a n) :=
    summable_sum (fun a _ => hU P a)
  have hR : Summable (fun n => ∑ P : J, ∑ a ∈ T P, U s P a n) :=
    summable_sum (fun P _ => hP P)
  have hbound (n : ℕ) : G s n ≤ E s n + ∑ P : J, ∑ a ∈ T P, U s P a n := by
    have hnonneg (P : J) : 0 ≤ ∑ a ∈ T P, U s P a n :=
      Finset.sum_nonneg (fun a _ => hU0 P a n)
    have hE0 : 0 ≤ E s n := by dsimp only [E]; split_ifs <;> first | exact hW0 _ _ | rfl
    by_cases hn : n ∈ Finset.range B
    · rw [show E s n = W s n from if_pos hn]
      exact (hdom s n).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => hnonneg P))
    by_cases hgood : bad n
    · obtain ⟨P,hPS,hunit⟩ := hB n (Nat.le_of_not_gt (hn ∘ Finset.mem_range.mpr)) hgood.1
        (hgood.2.trans (Nat.lt_succ_self k))
      let P' : J := ⟨P,hPS⟩
      let a : ZMod (D P') := n
      have ha : a ∈ T P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hunit⟩
      have heq : U s P' a n = W s n := by simp [U,W,a,vonMangoldt.residueClass]
      rw [show G s n = W s n from if_pos hgood, ← heq]
      refine le_trans ?_ (le_add_of_nonneg_left hE0)
      exact (Finset.single_le_sum (fun a _ => hU0 P' a n) ha).trans
        (Finset.single_le_sum (fun P _ => hnonneg P) (Finset.mem_univ P'))
    · rw [show G s n = 0 from if_neg hgood]
      exact add_nonneg hE0 (Finset.sum_nonneg fun P _ => hnonneg P)
  have hterms : (∑' n, E s n) = ∑ n ∈ Finset.range B, W s n := by
    rw [tsum_eq_sum (s := Finset.range B) (fun n hn => show E s n = 0 from if_neg hn)]
    apply Finset.sum_congr rfl
    exact fun n hn => if_pos hn
  have hle := ((summable_mangoldt_by_rpow hs).of_nonneg_of_le (hG0 s) (hdom s)).tsum_le_tsum
    hbound (hE.add hR)
  rw [hE.tsum_add hR,hterms,Summable.tsum_finsetSum (fun P _ => hP P)] at hle
  simp only [Summable.tsum_finsetSum (fun a _ => hU _ a)] at hle
  have hh := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hs.le)
  simp only [A, ← Finset.mul_sum, ← mul_add] at hsmall
  exact hh.trans_lt hsmall


private theorem prime_residueClass_abel_limit {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    Tendsto (fun s : ℝ => (s-1) * ∑' n : ℕ,
      if n.Prime ∧ (n : ZMod q) = a then Real.log (n:ℝ) / (n:ℝ)^s else 0)
      (𝓝[>] (1:ℝ)) (𝓝 ((q.totient:ℝ)⁻¹)) := by
  let W (s : ℝ) (n : ℕ) := vonMangoldt.residueClass a n / (n:ℝ)^s
  let H (s : ℝ) (n : ℕ) := if n.Prime then 0 else W s n
  let C := ∑' n, H 1 n
  have hH0 (s : ℝ) (n : ℕ) : 0 ≤ H s n := by
    dsimp only [H,W]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity)
  have hH_sum : Summable (H 1) := by
    simpa only [H,W,Real.rpow_one,ite_div,zero_div] using
      vonMangoldt.summable_residueClass_non_primes_div a
  have hH_le (s : ℝ) (hs : 1 < s) (n : ℕ) : H s n ≤ H 1 n := by
    dsimp only [H,W]
    split_ifs
    · exact le_rfl
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    rw [Real.rpow_one]
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg a _) hnr
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hs.le)
  have hH_summable (s : ℝ) (hs : 1 < s) : Summable (H s) :=
    hH_sum.of_nonneg_of_le (hH0 s) (hH_le s hs)
  have hC : Tendsto (fun s : ℝ => (s-1)*C) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => (s-1)*C) :=
      (continuous_id.sub continuous_const).mul continuous_const
    simpa only [sub_self,zero_mul] using
      tendsto_nhdsWithin_of_tendsto_nhds (h.continuousAt (x := (1:ℝ))).tendsto
  have hH_weight : Tendsto (fun s => (s-1)* ∑' n, H s n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
    · filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hs
      exact mul_nonneg (sub_nonneg.mpr hs.le) (tsum_nonneg (hH0 s))
    · filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hs
      exact mul_le_mul_of_nonneg_left ((hH_summable s hs).tsum_le_tsum (hH_le s hs) hH_sum)
        (sub_nonneg.mpr hs.le)
  have hlim := (residueClass_abel_limit ha).sub hH_weight
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hs
  have hW : Summable (W s) := (summable_mangoldt_by_rpow hs).of_nonneg_of_le
    (fun n => div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity))
    (fun n => div_le_div_of_nonneg_right (vonMangoldt.residueClass_le a n) (by positivity))
  change (s-1) * (∑' n, W s n) - (s-1) * (∑' n, H s n) = _
  rw [← mul_sub, ← hW.tsum_sub (hH_summable s hs)]
  congr 1
  refine tsum_congr fun n => ?_
  by_cases hp : n.Prime <;> by_cases hn : (n : ZMod q) = a <;>
    simp [H,W,hp,hn,vonMangoldt.residueClass, vonMangoldt_apply_prime]

/-- In any fixed reduced class, the proportion of prime inputs below a fixed
multiplicity bound tends to zero under the weights `log(n) / n^s` as `s` decreases to one. -/
theorem tendsto_small_prime_fiber_abel_fraction {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (k : ℕ) :
    Tendsto (fun s : ℝ =>
      (∑' n : ℕ, if n.Prime ∧ (n : ZMod q) = a ∧
        Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k then
        Real.log (n:ℝ) / (n:ℝ)^s else 0) /
      (∑' n : ℕ, if n.Prime ∧ (n : ZMod q) = a then Real.log (n:ℝ) / (n:ℝ)^s else 0))
      (𝓝[>] (1:ℝ)) (𝓝 0) := by
  classical
  let weight (s : ℝ) (n : ℕ) := Real.log (n:ℝ) / (n:ℝ)^s
  let small (n : ℕ) := Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < k
  let A (s : ℝ) (n : ℕ) := if n.Prime ∧ (n:ZMod q)=a ∧ small n then weight s n else 0
  let G (s : ℝ) (n : ℕ) := if n.Prime ∧ small n then weight s n else 0
  let B (s : ℝ) (n : ℕ) := if n.Prime ∧ (n:ZMod q)=a then weight s n else 0
  have hA0 (s : ℝ) (n : ℕ) : 0 ≤ A s n := by
    dsimp only [A,weight]
    split_ifs with hn
    · exact div_nonneg (by exact Real.log_nonneg (by exact_mod_cast hn.1.one_lt.le)) (by positivity)
    · rfl
  have hGdom (s : ℝ) (n : ℕ) : 0 ≤ G s n ∧ G s n ≤ vonMangoldt n / (n:ℝ)^s := by
    dsimp only [G,weight]
    by_cases hn : n.Prime ∧ small n
    · rw [if_pos hn,vonMangoldt_apply_prime hn.1]
      exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hn.1.one_lt.le)) (by positivity),le_rfl⟩
    · rw [if_neg hn]
      exact ⟨le_rfl,div_nonneg vonMangoldt_nonneg (by positivity)⟩
  have hAG (s : ℝ) (n : ℕ) : A s n ≤ G s n := by
    dsimp only [A,G]
    split_ifs with hA hG hG
    · rfl
    · exact False.elim (hG ⟨hA.1,hA.2.2⟩)
    · simpa only [G,if_pos hG] using (hGdom s n).1
    · rfl
  have hlim : Tendsto (fun s => (s-1)*∑' n, A s n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_small_prime_fiber_abel_weight k)
    · filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hs
      exact mul_nonneg (sub_nonneg.mpr hs.le) (tsum_nonneg (hA0 s))
    · filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hs
      have hG := (summable_mangoldt_by_rpow hs).of_nonneg_of_le
        (fun n => (hGdom s n).1) (fun n => (hGdom s n).2)
      exact mul_le_mul_of_nonneg_left ((hG.of_nonneg_of_le (hA0 s) (hAG s)).tsum_le_tsum
        (hAG s) hG) (sub_nonneg.mpr hs.le)
  have hq : ((q.totient:ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast q.totient.pos_of_neZero.ne')
  have hfrac := hlim.div (prime_residueClass_abel_limit ha) hq
  rw [zero_div] at hfrac
  apply hfrac.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Ioi 1)] with s hs
  change ((s-1)*∑' n, A s n) / ((s-1)*∑' n, B s n) = _
  rw [mul_div_mul_left _ _ (sub_ne_zero.mpr hs.ne')]

end PrimeAbelDensity

section NegativeOddRationalResidues

private def threeRowConstant (b : ℕ) : ℕ :=
  b * (b + 1) * (b * (b + 1) + 1) / 6

private theorem threeRowConstant_eq (b : ℕ) :
    96 * (threeRowConstant b : ℤ) = ((2 * (b : ℤ) + 1) ^ 2 - 1) * ((2 * (b : ℤ) + 1) ^ 2 + 3) := by
  let v := b * (b + 1)
  have h2 : 2 ∣ v * (v + 1) := (even_iff_two_dvd.mp (Nat.even_mul_succ_self b)).mul_right _
  have h3 : 3 ∣ v * (v + 1) := by
    have hv : v % 3 = 0 ∨ v % 3 = 2 := by
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      dsimp only [v]
      rw [Nat.mul_mod, Nat.add_mod b 1 3]
      rcases hr with hr | hr | hr <;> norm_num [hr]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod v 1 3]
    rcases hv with hv | hv <;> norm_num [hv]
  have h6 : 6 ∣ v * (v + 1) := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have h := Nat.mul_div_cancel' h6
  change 6 * threeRowConstant b = v * (v + 1) at h
  have he : 6 * (threeRowConstant b : ℤ) = (v : ℤ) * ((v : ℤ) + 1) := by exact_mod_cast h
  dsimp only [v] at he
  push_cast at he
  linear_combination 16 * he

private theorem odd_square_modEq_one_eight (d : ℕ) (hd : Odd d) : (d : ℤ) ^ 2 ≡ 1 [ZMOD 8] := by
  obtain ⟨s, hs⟩ := odd_iff_exists_bit1.mp hd
  obtain ⟨j, hj⟩ := even_iff_two_dvd.mp (Int.even_mul_succ_self (s : ℤ))
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-j, ?_⟩
  rw [hs]
  push_cast
  linear_combination -4 * hj

set_option maxHeartbeats 1000000 in
private theorem exists_odd_denominator_negative_seed (d r : ℕ) (hd : Odd d) (hr : 0 < r)
    (hc : d.Coprime r) :
    ∃ s : ThreeRowScaledSeed d (r : ℤ), (subdiagramCount (fromRows [s.a,s.b,1])).Coprime d := by
  obtain ⟨b₀, hb₀⟩ := odd_iff_exists_bit1.mp hd
  have hdpos : 0 < d := by omega
  let c := threeRowConstant b₀
  let V := c + r
  have hV : 0 < V := by dsimp [V]; omega
  let e := V.factorization 2
  let k := 2 ^ e
  let t := V / k
  let q := d + 8 * k
  let b := b₀ + 4 * k
  have hk : 0 < k := by dsimp [k]; positivity
  have hqd : (q : ℤ) = (d : ℤ) + 8 * (k : ℤ) := by simp [q]
  have hq : (q : ℤ) = 2 * (b : ℤ) + 1 := by
    exact_mod_cast (show q = 2 * b + 1 by dsimp [q, b]; omega)
  have hq9 : 9 ≤ (q : ℤ) := by
    have hk' : 0 < (k : ℤ) := by exact_mod_cast hk
    have hd' : 0 < (d : ℤ) := by exact_mod_cast hdpos
    omega
  have hkt : (k : ℤ) * (t : ℤ) = (c : ℤ) + (r : ℤ) := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self V 2
  have hto : Odd t := by
    have ht := Nat.not_dvd_ordCompl Nat.prime_two hV.ne'
    simpa only [Nat.two_dvd_ne_zero, Nat.odd_iff] using ht
  have hc96 : 96 * (c : ℤ) = ((d : ℤ) ^ 2 - 1) * ((d : ℤ) ^ 2 + 3) := by
    rw [hb₀]
    push_cast
    exact threeRowConstant_eq b₀
  have hQ96 : 96 * (threeRowConstant b : ℤ) = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 + 3) := by
    rw [hq]
    exact threeRowConstant_eq b
  let D : ℤ := d
  let Q : ℤ := q
  let K : ℤ := k
  let T : ℤ := t
  let R : ℤ := r
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast hdpos
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hQ : 1 ≤ Q := by omega
  have hK : Q = D + 8 * K := hqd
  have hQb : Q = 2 * (b : ℤ) + 1 := hq
  change 9 ≤ Q at hq9
  let l := D ^ 2 * (Q + D) + 12 * T
  let A := D * (Q ^ 2 + D * Q + D ^ 2 + 2)
  have hk3 : K ^ 2 ≡ 1 [ZMOD 3] := by
    have he : (2 : ℤ) ^ 2 ≡ 1 [ZMOD 3] := by decide
    simpa only [K, k, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm e 2, one_pow] using he.pow e
  have ha3 : (3 : ℤ) ∣ A := by
    have hh : 64 * K ^ 2 + 2 ≡ 0 [ZMOD 3] :=
      ((hk3.mul_left 64).add_right 2).trans (by decide)
    have he : Q ^ 2 + D * Q + D ^ 2 + 2 = 64 * K ^ 2 + 2 + 3 * Q * D := by rw [hK]; ring
    have hdiv := (Int.modEq_zero_iff_dvd.mp hh).add (show (3 : ℤ) ∣ 3 * Q * D from (dvd_mul_right 3 Q).mul_right D)
    dsimp only [A]
    rw [he]
    exact hdiv.mul_left D
  obtain ⟨x₀, hx₀⟩ := ha3
  let x := x₀ + 4 * T
  have h3x : 3 * x = D * (Q ^ 2 + 2) + l := by
    dsimp only [x, l, A] at *
    linear_combination -hx₀
  have hl : 6 * D ^ 2 ≤ l := by
    dsimp only [l]
    nlinarith only [hT, mul_nonneg (sq_nonneg D) (show 0 ≤ Q + D - 6 by omega)]
  have hlpos : 0 < l := (mul_pos (by decide) (sq_pos_of_ne_zero (show D ≠ 0 by omega))).trans_le hl
  have hx : Q + 2 ≤ x := by
    have hh : Q ^ 2 + 2 ≤ 3 * x := by
      nlinarith only [h3x, hlpos, mul_nonneg (show 0 ≤ D - 1 by omega) (show 0 ≤ Q ^ 2 + 2 by positivity)]
    nlinarith only [hh, mul_nonneg (show 0 ≤ Q - 4 by omega) (show 0 ≤ Q + 1 by omega)]
  have hlK : l * (Q - D) = D ^ 2 * (Q ^ 2 + 2) + 96 * R - 3 := by
    change K * T = (c : ℤ) + R at hkt
    change 96 * (c : ℤ) = (D ^ 2 - 1) * (D ^ 2 + 3) at hc96
    dsimp only [l]
    linear_combination 12 * T * hK + 96 * hkt + hc96
  have hy : 3 * D * x + 96 * R - l * Q = 3 := by
    linear_combination D * h3x - hlK
  have hd8 : D ^ 2 ≡ 1 [ZMOD 8] := odd_square_modEq_one_eight d hd
  have hqd8 : Q ≡ D [ZMOD 8] := Int.modEq_iff_dvd.mpr ⟨-K, by rw [hK]; ring⟩
  have hq8 : Q ^ 2 ≡ 1 [ZMOD 8] := (hqd8.pow 2).trans hd8
  have hdq8 : D * Q ≡ 1 [ZMOD 8] := by
    simpa only [pow_two] using ((Int.ModEq.refl D).mul hqd8).trans (by simpa only [pow_two] using hd8)
  have hA8 : A ≡ 5 * D [ZMOD 8] := by
    have hh := (((hq8.add hdq8).add hd8).add_right 2).mul_left D
    simpa only [A, show (1 : ℤ) + 1 + 1 + 2 = 5 by decide, mul_comm D 5] using hh
  have hxq8 : x + Q ≡ 4 [ZMOD 8] := by
    have hsum : 3 * (x + Q) ≡ 3 * (4 * T) [ZMOD 8] := by
      have him := (hA8.add_right (12 * T)).add (hqd8.mul_left 3)
      have he : 3 * (x + Q) = A + 12 * T + 3 * Q := by
        dsimp only [x]
        linear_combination -hx₀
      rw [he]
      apply him.trans
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-D, by ring⟩
    have h3 : (3 : ℤ) * 3 ≡ 1 [ZMOD 8] := by decide
    have hh := ((h3.mul_right (x + Q)).symm.trans (by simpa only [mul_assoc] using hsum.mul_left 3)).trans
      (h3.mul_right (4 * T))
    have h4 : x + Q ≡ 4 * T [ZMOD 8] := by simpa only [one_mul] using hh
    obtain ⟨j, hj⟩ := odd_iff_exists_bit1.mp hto
    apply h4.trans
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(j : ℤ), by dsimp [T]; rw [hj]; push_cast; ring⟩
  obtain ⟨j, hj⟩ := hxq8.symm.dvd
  let a := 2 * j.toNat
  have hjpos : 0 ≤ j := by omega
  have hax : x = 4 * ((a : ℤ) + 1) - Q := by
    dsimp only [a]
    push_cast
    rw [Int.toNat_of_nonneg hjpos]
    omega
  have hfit : b ≤ a := by omega
  have hcong : (24 : ℤ) ∣ (l + 6 * D) * Q - 96 * R - 12 * D := by
    have h8 : D * (x + 2 * Q - 4) ≡ 1 [ZMOD 8] := by
      have he : x + 2 * Q - 4 ≡ Q [ZMOD 8] := by
        convert hxq8.add_right (Q - 4) using 1 <;> ring
      exact (he.mul_left D).trans hdq8
    obtain ⟨z, hz⟩ := h8.dvd
    exact ⟨-z, by linear_combination -hy - 3 * hz⟩
  let s : ThreeRowScaledSeed d (r : ℤ) := {
    a := a
    b := b
    l := l
    hl := hl
    fits := hfit
    equation := by
      dsimp only [threeRowsScaledEquation]
      rw [← hQb, ← hax]
      change x * (3 * D * x + 96 * R - l * Q) = D * Q ^ 2 + l + 2 * D
      rw [hy]
      linear_combination h3x
    orbit_x_pos := by
      rw [← hQb]
      change 0 < (l ^ 2 + 12 * D ^ 2) * Q - 96 * R * l
      have he : l * Q - 96 * R = 3 * D * x - 3 := by linarith only [hy]
      have h₁ : 0 ≤ 3 * D * x - 3 := by
        nlinarith only [mul_nonneg (show 0 ≤ D - 1 by omega) (show 0 ≤ x by omega), hx, hq9]
      have h₂ : 0 < 12 * D ^ 2 * Q := by positivity
      calc
        0 < l * (3 * D * x - 3) + 12 * D ^ 2 * Q :=
          add_pos_of_nonneg_of_pos (mul_nonneg hlpos.le h₁) h₂
        _ = _ := by linear_combination -l * he
    orbit_y_pos := by
      rw [← hQb, ← hax]
      change 0 < 6 * D * x + 96 * R - l * Q
      nlinarith only [hy, mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ x by omega)]
    congruence := by rw [← hQb]; exact hcong
  }
  let M := subdiagramCount (fromRows [a,b,1])
  have hM : 4 * (M : ℤ) = Q * x + 1 := by
    have hh : (M : ℤ) + (b : ℤ) * ((b : ℤ) + 1) = ((a : ℤ) + 1) * (2 * (b : ℤ) + 1) := by
      exact_mod_cast (three_rows_moments a b hfit).1
    rw [← hQb] at hh
    have hh' : Q ^ 2 - 1 = 4 * (b : ℤ) * ((b : ℤ) + 1) := by rw [hQb]; ring
    linear_combination 4 * hh - Q * hax + hh'
  have hMul : k * M = d * threeRowConstant b + r * q := by
    have he : (24 : ℤ) * K * x = D * Q * (Q ^ 2 + 2) + 96 * R - 3 := by
      linear_combination -3 * x * hK + Q * h3x - hy
    change 96 * (threeRowConstant b : ℤ) = (Q ^ 2 - 1) * (Q ^ 2 + 3) at hQ96
    have hh : K * (M : ℤ) = D * (threeRowConstant b : ℤ) + R * Q := by
      have hh' : 96 * (K * (M : ℤ) - D * (threeRowConstant b : ℤ) - R * Q) = 0 := by
        linear_combination 24 * K * hM + Q * he - 3 * hK - D * hQ96
      linarith only [hh']
    dsimp only [D, Q, K, R] at hh
    exact_mod_cast hh
  have hd2 : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa only [Nat.two_dvd_ne_zero, Nat.odd_iff] using hd)).symm
  have hqcop : d.Coprime q := by
    have he : d.Coprime (8 * k) := Nat.coprime_mul_iff_right.mpr
      ⟨by simpa only [show 8 = 2 ^ 3 by decide] using hd2.pow_right 3, hd2.pow_right e⟩
    dsimp only [q]
    rw [add_comm, Nat.coprime_add_self_right]
    exact he
  have hMulcop : d.Coprime (k * M) := by
    rw [hMul, add_comm, Nat.coprime_add_mul_left_right]
    exact Nat.coprime_mul_iff_right.mpr ⟨hc, hqcop⟩
  exact ⟨s, (Nat.coprime_mul_iff_right.mp hMulcop).2.symm⟩

/-- Every reduced strictly negative rational with odd denominator has infinitely
many matching tails whose periods are coprime to that denominator. -/
theorem infinite_negative_odd_rational_matches (d r : ℕ) (hd : Odd d) (hr : 0 < r)
    (hc : d.Coprime r) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d : ℤ) * (tailBase μ : ℤ) ≡ -(r : ℤ) [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  obtain ⟨s, hseed⟩ := exists_odd_denominator_negative_seed d r hd hr hc
  have hdpos : 0 < d := hd.pos
  apply (infinite_scaled_lifts s hdpos d hdpos).mono
  rintro μ ⟨hm, hmod⟩
  exact ⟨hmod.gcd_eq.symm.trans hseed, hm⟩

/-- Agreement with a strictly negative rational at the moduli prime to its odd
denominator suffices for infinitely many matching tails. -/
theorem infinite_profile_matches_agree_with_negative_odd_rational (P : ResidueProfile) (d r : ℕ)
    (hd : Odd d) (hr : 0 < r) (hc : d.Coprime r)
    (hP : ∀ m : ℕ, 0 < m → m.Coprime d →
      (d : ℤ) * (P.value m : ℤ) ≡ -(r : ℤ) [ZMOD (m : ℤ)]) :
    {μ | profileMatches P μ}.Infinite := by
  apply (infinite_negative_odd_rational_matches d r hd hr hc).mono
  rintro μ ⟨hc', hm⟩
  exact profileMatches_of_scaled_modEq P hc' hm (hP _ (count_pos μ) hc')

open Filter

/-- A family of explicit subsequences on which the multiplicities grow, one for each
reduced negative rational with odd denominator greater than one. -/
theorem tendsto_fiber_along_negative_odd_rational (d r : ℕ) (hd : Odd d) (hd1 : 1 < d)
    (hr : 0 < r) (hc : d.Coprime r) :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram |
      subdiagramCount μ = r * ((d - 1) * d ^ (j.factorial - 1) - 1)}) atTop atTop := by
  apply tendsto_fiber_of_eventual_tail_matches (infinite_negative_odd_rational_matches d r hd hr hc)
  · apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop (B + 1)] with j hj
    have hB : B < d ^ (j.factorial - 1) := by
      have he : B ≤ j.factorial - 1 := by have := Nat.self_le_factorial j; omega
      exact he.trans_lt (Nat.lt_pow_self hd1)
    have hm : d ^ (j.factorial - 1) ≤ (d - 1) * d ^ (j.factorial - 1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d ^ (j.factorial - 1))
        (show 1 ≤ d - 1 by omega)
    have hle : B ≤ (d - 1) * d ^ (j.factorial - 1) - 1 := by omega
    exact hle.trans (by simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right ((d - 1) * d ^ (j.factorial - 1) - 1) hr)
  · rintro μ ⟨hm, he⟩
    let m := subdiagramCount μ
    filter_upwards [eventually_ge_atTop m.totient] with j hj
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr (count_pos μ)) hj
    have hp : d ^ j.factorial ≡ 1 [MOD m] := by
      rw [hk, pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient hm.symm).pow k
    have hpow : d * d ^ (j.factorial - 1) = d ^ j.factorial := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.factorial_pos j)]
    have hpos : 1 ≤ (d - 1) * d ^ (j.factorial - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega : 0 < d))
    apply tailMatches_of_scaled_modEq hm he
    rw [Nat.cast_mul, Int.natCast_sub hpos, Nat.cast_mul, Nat.cast_one]
    have hrel : (d : ℤ) * ((r : ℤ) * (((d - 1 : ℕ) : ℤ) * (d ^ (j.factorial - 1) : ℕ) - 1)) =
        ((r : ℤ) * ((d - 1 : ℕ) : ℤ)) * (d ^ j.factorial : ℕ) - (r : ℤ) * d := by
      rw [← hpow, Nat.cast_mul]
      ring
    rw [hrel]
    have hp' := ((Int.natCast_modEq_iff.mpr hp).mul_left
      ((r : ℤ) * ((d - 1 : ℕ) : ℤ))).sub_right ((r : ℤ) * d)
    rw [show ((r : ℤ) * ((d - 1 : ℕ) : ℤ)) * (↑(1 : ℕ) : ℤ) - (r : ℤ) * d = -(r : ℤ) by
      rw [Int.natCast_sub (by omega : 1 ≤ d)]
      push_cast
      ring] at hp'
    exact hp'

end NegativeOddRationalResidues

section ShiftedDivisors

open scoped Nat

private theorem mem_replicated_rows {w h i j : ℕ} :
    (i, j) ∈ fromRows (List.replicate h w) ↔ i < h ∧ j < w := by
  induction h generalizing i with
  | zero => simp [fromRows]
  | succ h ih =>
    cases i with
    | zero => simp [List.replicate_succ, fromRows]
    | succ i =>
      simp only [List.replicate_succ, fromRows, mem_prependRow_succ, mem_capWidth, ih,
        Nat.succ_lt_succ_iff]
      tauto

private theorem mem_dropFirstCol {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropFirstCol μ ↔ (i, j + 1) ∈ μ := by
  simp [dropFirstCol]

private theorem dropFirstRow_replicate (w h : ℕ) :
    dropFirstRow (fromRows (List.replicate (h + 1) w)) = fromRows (List.replicate h w) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_dropFirstRow, mem_replicated_rows, Nat.add_lt_add_iff_right]

private theorem dropFirstCol_replicate (w h : ℕ) :
    dropFirstCol (fromRows (List.replicate h (w + 1))) = fromRows (List.replicate h w) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_dropFirstCol, mem_replicated_rows, Nat.add_lt_add_iff_right]

private theorem colLen_replicated_rows (w h : ℕ) (hw : 0 < w) :
    (fromRows (List.replicate h w)).colLen 0 = h := by
  apply eq_of_lt_iff_lt
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_replicated_rows, and_iff_left hw]

private theorem rowLen_extendCol_of_pos (μ : YoungDiagram) (b : ℕ) (hw : 0 < μ.rowLen 0) :
    (extendCol μ b).rowLen 0 = μ.rowLen 0 := by
  apply eq_of_lt_iff_lt
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_extendCol, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro (hj | ⟨rfl, _⟩)
    · exact hj
    · exact hw
  · exact Or.inl

private theorem rowLen_extend_arms_of_pos (μ : YoungDiagram) (a b : ℕ) (hw : 0 < μ.rowLen 0) :
    (extendRow (extendCol μ b) a).rowLen 0 = μ.rowLen 0 + a := by
  rw [extendRow, rowLen_prependRow, rowLen_extendCol_of_pos μ b hw]

private theorem count_single_row (w : ℕ) : subdiagramCount (fromRows [w]) = w + 1 := by
  rw [subdiagramCount_fromRows]
  simp [countRows]

private theorem twice_count_two_row_rectangle (w : ℕ) :
    2 * subdiagramCount (fromRows [w,w]) = (w + 1) * (w + 2) := by
  rw [subdiagramCount_fromRows]
  simp only [List.headD_cons, countRows, min_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  change 2 * (∑ j ∈ Finset.range (w + 1), (min j w + 1)) = _
  have h : (∑ j ∈ Finset.range (w + 1), (min j w + 1)) = ∑ j ∈ Finset.range (w + 1), (j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one]
  have he := Finset.sum_range_id_mul_two (w + 1)
  rw [Nat.add_sub_cancel] at he
  nlinarith [he]

/-- The exact count for two rows of base width `w`, with the top row and first
column extended independently. -/
theorem subdiagramCount_two_rows_extended_arms (w : ℕ) (hw : 0 < w) (a b : ℕ) :
    2 * subdiagramCount (extendRow (extendCol (fromRows [w,w]) b) a) =
      (w + 1 + 2 * a) * (w + 1 + w * b) + (w + 1) := by
  let μ := fromRows [w,w]
  have hrow : dropFirstRow μ = fromRows [w] := dropFirstRow_replicate w 1
  have hcol : dropFirstCol μ = fromRows [w-1,w-1] := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    simpa only [μ, List.replicate_succ, List.replicate_zero, Nat.succ_eq_add_one, Nat.add_sub_cancel] using dropFirstCol_replicate v 2
  have hint : dropFirstCol (dropFirstRow μ) = fromRows [w-1] := by
    rw [hrow]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    simpa only [List.replicate_succ, List.replicate_zero, Nat.succ_eq_add_one, Nat.add_sub_cancel] using dropFirstCol_replicate v 1
  have hheight : 0 < μ.colLen 0 := by
    rw [show μ.colLen 0 = 2 from colLen_replicated_rows w 2 hw]
    decide
  change 2 * subdiagramCount (extendRow (extendCol μ b) a) =
    (w + 1 + 2 * a) * (w + 1 + w * b) + (w + 1)
  rw [subdiagramCount_extend_arms μ hheight, hint, hrow, hcol, count_single_row, count_single_row,
    Nat.sub_add_cancel (show 1 ≤ w from hw)]
  have h₁ := twice_count_two_row_rectangle w
  have h₂ := twice_count_two_row_rectangle (w - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ w from hw),
    show w - 1 + 2 = w + 1 by omega] at h₂
  dsimp only [μ]
  nlinarith only [h₁, congrArg (b * ·) h₂]

private theorem subdiagramCount_one_cell_extended_arms (a b : ℕ) :
    subdiagramCount (extendRow (extendCol (fromRows [1]) b) a) = 1 + (a + 1) * (b + 1) := by
  let μ := fromRows [1]
  have hrow : dropFirstRow μ = ⊥ := dropFirstRow_replicate 1 0
  have hcol : dropFirstCol μ = fromRows [0] := dropFirstCol_replicate 0 1
  have hbot : dropFirstCol ⊥ = ⊥ := by
    apply SetLike.ext
    rintro ⟨i,j⟩
    simp [mem_dropFirstCol]
  have hheight : 0 < μ.colLen 0 := by
    rw [show μ.colLen 0 = 1 from colLen_replicated_rows 1 1 (by decide)]
    decide
  change subdiagramCount (extendRow (extendCol μ b) a) = _
  have h : subdiagramCount μ = 2 := count_single_row 1
  rw [subdiagramCount_extend_arms μ hheight, hrow, hcol, hbot, h, count_single_row 0, subdiagramCount_bot]
  ring

private def nontrivialDivisors (n : ℕ) : Finset ℕ :=
  (n.divisors.erase 1).erase n

private theorem card_nontrivialDivisors {n : ℕ} (hn : 1 < n) :
    (nontrivialDivisors n).card = n.divisors.card - 2 := by
  unfold nontrivialDivisors
  have h₁ := Nat.one_mem_divisors.mpr (show n ≠ 0 by omega)
  have h₂ : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr
    ⟨by omega, Nat.mem_divisors_self n (by omega)⟩
  rw [Finset.card_erase_of_mem h₂, Finset.card_erase_of_mem h₁]
  omega

private theorem nontrivialDivisors_odd_factors {N x : ℕ} (hN : Odd N) (hx : x ∈ nontrivialDivisors N) :
    2 * ((x - 3) / 2) + 3 = x ∧ 2 * ((N / x - 3) / 2) + 3 = N / x ∧ x * (N / x) = N := by
  have hmem := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
  have hp : x * (N / x) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem.2)
  have hoddprod : Odd (x * (N / x)) := by rw [hp]; exact hN
  have hmod : Odd x ∧ Odd (N / x) := Nat.odd_mul.mp hoddprod
  have hx1 : x ≠ 1 := hmem.1
  have hy1 : N / x ≠ 1 := by
    intro hy
    rw [hy, mul_one] at hp
    exact (Finset.mem_erase.mp hx).1 hp
  have hodd (a : ℕ) (ho : Odd a) (ha : a ≠ 1) : 2 * ((a - 3) / 2) + 3 = a := by
    obtain ⟨t, ht⟩ := odd_iff_exists_bit1.mp ho
    omega
  exact ⟨hodd _ hmod.1 hx1, hodd _ hmod.2 hy1, hp⟩

/-- Hook diagrams and diagrams with a single box strictly below both first edges
give a pointwise lower bound from two shifted divisor counts. -/
theorem shifted_divisor_lower_bound {n : ℕ} (hn : 3 ≤ n) :
    (n - 1).divisors.card + ((2 * n - 3).divisors.card - 2) ≤
      Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  let N := 2 * n - 3
  let A := (n - 1).divisors
  let B := nontrivialDivisors N
  let T := {μ : YoungDiagram | subdiagramCount μ = n}
  let : Finite T := (subdiagramCount_fiber_finite n).to_subtype
  let hook (x : {x // x ∈ A}) : YoungDiagram :=
    extendRow (extendCol (fromRows [1]) ((n - 1) / x.val - 1)) (x.val - 1)
  let box (x : {x // x ∈ B}) : YoungDiagram :=
    extendRow (extendCol (fromRows [2,2]) ((N / x.val - 3) / 2)) ((x.val - 3) / 2)
  have ho : Odd N := Nat.odd_iff.mpr (by dsimp [N]; omega)
  have hh (x : {x // x ∈ A}) : subdiagramCount (hook x) = n := by
    have hp : x.val * ((n - 1) / x.val) = n - 1 :=
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.property)
    have hx := Nat.pos_of_mem_divisors x.property
    have hy : 0 < (n - 1) / x.val := by
      by_contra! h
      simp only [Nat.eq_zero_of_le_zero h, mul_zero] at hp
      omega
    dsimp only [hook]
    rw [subdiagramCount_one_cell_extended_arms, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, hp]
    omega
  have hb (x : {x // x ∈ B}) : subdiagramCount (box x) = n := by
    obtain ⟨hx, hy, hp⟩ := nontrivialDivisors_odd_factors ho x.property
    have ht := subdiagramCount_two_rows_extended_arms 2 (by decide)
      ((x.val - 3) / 2) ((N / x.val - 3) / 2)
    rw [show 2 + 1 + 2 * ((x.val - 3) / 2) = x.val by omega,
      show 2 + 1 + 2 * ((N / x.val - 3) / 2) = N / x.val by omega, hp] at ht
    change 2 * subdiagramCount (box x) = N + 3 at ht
    dsimp [N] at ht
    omega
  let emit : ({x // x ∈ A} ⊕ {x // x ∈ B}) → T :=
    Sum.elim (fun x => ⟨hook x, hh x⟩) (fun x => ⟨box x, hb x⟩)
  have hwA (x : {x // x ∈ A}) : (hook x).rowLen 0 = x.val := by
    dsimp only [hook]
    rw [rowLen_extend_arms_of_pos _ _ _ (by simp), rowLen_fromRows_cons]
    have hx := Nat.pos_of_mem_divisors x.property
    omega
  have hwB (x : {x // x ∈ B}) : 2 * (box x).rowLen 0 - 1 = x.val := by
    obtain ⟨hx, _, _⟩ := nontrivialDivisors_odd_factors ho x.property
    dsimp only [box]
    rw [rowLen_extend_arms_of_pos _ _ _ (by simp), rowLen_fromRows_cons]
    omega
  have hcellA (x : {x // x ∈ A}) : (1,1) ∉ hook x := by
    have hc : (1,1) ∉ fromRows [1] := by
      change (1,1) ∉ fromRows (List.replicate 1 1)
      simp only [mem_replicated_rows, lt_self_iff_false, and_self, not_false_eq_true]
    dsimp only [hook]
    simp [mem_extendRow, mem_extendCol, hc]
  have hcellB (x : {x // x ∈ B}) : (1,1) ∈ box x := by
    have hc : (1,1) ∈ fromRows [2,2] := by
      change (1,1) ∈ fromRows (List.replicate 2 2)
      rw [mem_replicated_rows]
      decide
    dsimp only [box]
    simp [mem_extendRow, mem_extendCol, hc]
  have hinj : Function.Injective emit := by
    intro u v h
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        have he : hook x = hook y := congrArg Subtype.val h
        have hw := congrArg (fun μ : YoungDiagram => μ.rowLen 0) he
        rw [hwA x, hwA y] at hw
        exact congrArg Sum.inl (Subtype.ext hw)
      | inr y =>
        have he : hook x = box y := congrArg Subtype.val h
        exact (hcellA x (he ▸ hcellB y)).elim
    | inr x =>
      cases v with
      | inl y =>
        have he : box x = hook y := congrArg Subtype.val h
        exact (hcellA y (he ▸ hcellB x)).elim
      | inr y =>
        have he : box x = box y := congrArg Subtype.val h
        have hw := congrArg (fun μ : YoungDiagram => 2 * μ.rowLen 0 - 1) he
        rw [hwB x, hwB y] at hw
        exact congrArg Sum.inr (Subtype.ext hw)
  have hcard := Nat.card_le_card_of_injective emit hinj
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_coe, Nat.card_coe_set_eq] at hcard
  dsimp only [A, B, T] at hcard
  rwa [card_nontrivialDivisors (show 1 < N by dsimp [N]; omega)] at hcard

private theorem twice_count_two_rows (b a : ℕ) :
    2 * subdiagramCount (fromRows [b + a,b]) = (b + 1) * (b + 2 + 2 * a) := by
  let μ := fromRows [b,b]
  have hdrop : dropFirstRow μ = fromRows [b] := dropFirstRow_replicate b 1
  have hshape : extendRow μ a = fromRows [b + a,b] := by
    unfold extendRow
    apply SetLike.ext
    rintro ⟨i,j⟩
    cases i with
    | zero => simp [μ, fromRows]
    | succ i =>
      rw [mem_prependRow_succ]
      change (i,j) ∈ dropFirstRow μ ↔
        (i + 1,j) ∈ prependRow (b + a) (capWidth (b + a) (fromRows [b])) _
      rw [mem_prependRow_succ, hdrop,
        capWidth_eq_self (by simpa only [rowLen_fromRows_cons] using (Nat.le_add_right b a))]
  rw [← hshape, subdiagramCount_extendRow, hdrop, count_single_row, Nat.mul_add]
  change 2 * subdiagramCount (fromRows [b,b]) + 2 * (a * (b + 1)) = _
  rw [twice_count_two_row_rectangle]
  ring

private theorem rowLen_one_two_rows (a b : ℕ) (hb : b ≤ a) :
    (dropFirstRow (fromRows [a,b])).rowLen 0 = b := by
  have he : fromRows [a,b] = prependRow a (fromRows [b])
      (by simpa only [rowLen_fromRows_cons] using hb) := by
    change prependRow a (capWidth a (fromRows [b])) _ = _
    congr 1
    exact capWidth_eq_self (by simpa only [rowLen_fromRows_cons] using hb)
  rw [he, dropFirstRow_prependRow, rowLen_fromRows_cons]

private theorem factors_from_odd_part {n d : ℕ} (hn : 0 < n)
    (hd : d ∈ (ordCompl[2] n).divisors) :
    let e := (2 * n) / d
    let x := min d e
    let y := max d e
    0 < x ∧ x < y ∧ x * y = 2 * n ∧ (x + y) % 2 = 1 ∧
      (if x % 2 = 1 then x else y) = d := by
  let e := (2 * n) / d
  have hd' := Nat.pos_of_mem_divisors hd
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hdod : d % 2 = 1 := by
    by_contra h
    have hh : d % 2 = 0 := by omega
    exact (Nat.not_dvd_ordCompl Nat.prime_two hn.ne')
      ((Nat.dvd_of_mod_eq_zero hh).trans hdiv)
  have heq : d * e = 2 * n :=
    Nat.mul_div_cancel' ((hdiv.trans (Nat.ordCompl_dvd n 2)).trans (dvd_mul_left n 2))
  have hepos : 0 < e := by
    by_contra h
    simp only [Nat.eq_zero_of_not_pos h, mul_zero] at heq
    omega
  have heeven : e % 2 = 0 := by
    have h : (d * e) % 2 = 0 := by rw [heq]; omega
    rwa [Nat.mul_mod, hdod, one_mul, Nat.mod_mod] at h
  change 0 < min d e ∧ min d e < max d e ∧ min d e * max d e = 2 * n ∧
    (min d e + max d e) % 2 = 1 ∧ (if min d e % 2 = 1 then min d e else max d e) = d
  by_cases hde : d ≤ e
  · simp only [min_eq_left hde, max_eq_right hde, hdod, if_true]
    exact ⟨hd', by omega, heq, by omega, trivial⟩
  · have he' : e ≤ d := Nat.le_of_not_ge hde
    simp only [min_eq_right he', max_eq_left he', heeven, if_false, zero_ne_one]
    exact ⟨hepos, by omega, (mul_comm _ _).trans heq, by omega, trivial⟩

/-- Every divisor of the odd part of the count gives a distinct diagram with at
most two nonempty rows. -/
theorem oddPart_divisor_lower_bound {n : ℕ} (hn : 0 < n) :
    (ordCompl[2] n).divisors.card ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  let A := (ordCompl[2] n).divisors
  let T := {μ : YoungDiagram | subdiagramCount μ = n}
  let : Finite T := (subdiagramCount_fiber_finite n).to_subtype
  let x (d : {d // d ∈ A}) := min d.val ((2 * n) / d.val)
  let y (d : {d // d ∈ A}) := max d.val ((2 * n) / d.val)
  let b (d : {d // d ∈ A}) := x d - 1
  let a (d : {d // d ∈ A}) := (y d - x d - 1) / 2
  let μ (d : {d // d ∈ A}) := fromRows [b d + a d, b d]
  have hf (d : {d // d ∈ A}) : 0 < x d ∧ x d < y d ∧ x d * y d = 2*n ∧
      (x d + y d) % 2 = 1 ∧ (if x d % 2 = 1 then x d else y d) = d.val :=
    factors_from_odd_part hn d.property
  have hxy (d : {d // d ∈ A}) : b d + 1 = x d ∧ b d + 2 + 2 * a d = y d := by
    obtain ⟨hx, hy, _, hodd, _⟩ := hf d
    dsimp only [b, a]
    omega
  have hc (d : {d // d ∈ A}) : subdiagramCount (μ d) = n := by
    have h := twice_count_two_rows (b d) (a d)
    rw [(hxy d).1, (hxy d).2, (hf d).2.2.1] at h
    change 2 * subdiagramCount (μ d) = 2 * n at h
    omega
  let f (d : {d // d ∈ A}) : T := ⟨μ d, hc d⟩
  have hinj : Function.Injective f := by
    intro d e h
    have he : μ d = μ e := congrArg Subtype.val h
    have hb : b d = b e := by
      have hh := congrArg (fun ν : YoungDiagram => (dropFirstRow ν).rowLen 0) he
      dsimp only [μ] at hh
      rwa [rowLen_one_two_rows _ _ (Nat.le_add_right _ _), rowLen_one_two_rows _ _ (Nat.le_add_right _ _)] at hh
    have ha : a d = a e := by
      have hh := congrArg (fun ν : YoungDiagram => ν.rowLen 0) he
      dsimp only [μ] at hh
      simp only [rowLen_fromRows_cons] at hh
      omega
    have hxx : x d = x e := (hxy d).1.symm.trans (hb ▸ (hxy e).1)
    have hyy : y d = y e := by
      rw [← (hxy d).2, ← (hxy e).2, hb, ha]
    apply Subtype.ext
    rw [← (hf d).2.2.2.2, ← (hf e).2.2.2.2, hxx, hyy]
  have hcard := Nat.card_le_card_of_injective f hinj
  rwa [Nat.card_eq_fintype_card (α := {d // d ∈ A}), Fintype.card_coe, Nat.card_coe_set_eq] at hcard

/-- If the base has an odd prime factor, every exponent gives a linear lower bound
on the multiplicity of that power. -/
theorem pow_fiber_ge_exponent_succ {b p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpb : p ∣ b)
    (hb : 0 < b) (e : ℕ) :
    e + 1 ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = b ^ e} := by
  have hn : 0 < b ^ e := pow_pos hb _
  have hpd : p ^ e ∣ b ^ e := pow_dvd_pow_of_dvd hpb _
  have hnot : ¬ 2 ∣ p ^ e := by
    intro h
    have hp' := Nat.prime_two.dvd_of_dvd_pow h
    exact (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp').symm
  have hd := Nat.dvd_ordCompl_of_dvd_not_dvd hpd hnot
  have hn' := Nat.ordCompl_pos 2 hn.ne'
  have he : e + 1 = (p ^ e).divisors.card := by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  rw [he]
  exact (Finset.card_le_card (Nat.divisors_subset_of_dvd hn'.ne' hd)).trans (oddPart_divisor_lower_bound hn)

open Filter

theorem tendsto_fiber_along_powers_of_base_with_odd_prime {b p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpb : p ∣ b) (hb : 0 < b) :
    Tendsto (fun e : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = b ^ e}) atTop atTop :=
  tendsto_atTop_atTop.mpr fun k => ⟨k, fun e he => (he.trans (Nat.le_succ e)).trans
    (pow_fiber_ge_exponent_succ hp hp3 hpb hb e)⟩

/-- A prime dividing the base contributes one divisor per exponent to every power. -/
private theorem exponent_succ_le_card_divisors_pow {b p : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hpb : p ∣ b) (e : ℕ) : e + 1 ≤ (b ^ e).divisors.card := by
  have hn : 0 < b ^ e := pow_pos hb _
  have hd : p ^ e ∣ b ^ e := pow_dvd_pow_of_dvd hpb _
  have hdcard : (p ^ e).divisors.card = e + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  rw [← hdcard]
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd)

/-- The multiplicities diverge along all positive exponents of any base greater than one
when one is added to each power. -/
theorem tendsto_fiber_along_one_add_powers {b : ℕ} (hb : 1 < b) :
    Tendsto (fun e : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = b ^ e + 1}) atTop atTop := by
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  apply tendsto_atTop_atTop.mpr
  intro K
  refine ⟨max K 1, fun e he => ?_⟩
  have h1 : 1 ≤ e := (le_max_right _ _).trans he
  have hn : 3 ≤ b ^ e + 1 := by
    have hle := Nat.pow_le_pow_right (show 0 < b by omega) h1
    rw [pow_one] at hle
    omega
  have hD := exponent_succ_le_card_divisors_pow hp (show 0 < b by omega) hpb e
  have h := shifted_divisor_lower_bound hn
  rw [Nat.add_sub_cancel] at h
  exact (show K ≤ e + 1 from (le_max_left _ _).trans (he.trans (Nat.le_succ _))).trans
    (hD.trans ((Nat.le_add_right _ _).trans h))

private theorem odd_factor_pair_sum_mod_four {x y n : ℕ} (hn : 0 < n)
    (h : x * y = 4 * n - 1) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ (x + y) % 4 = 0 ∧ x ≠ y := by
  have hp : (x * y) % 4 = 3 := by rw [h]; omega
  have hp2 : (x * y) % 2 = 1 := by rw [h]; omega
  have hOdd : Odd x ∧ Odd y := Nat.odd_mul.mp (Nat.odd_iff.mpr hp2)
  have hy2 := Nat.odd_iff.mp hOdd.2
  have hx2 := Nat.odd_iff.mp hOdd.1
  refine ⟨hx2, hy2, ?_, ?_⟩
  · have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
    have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
    rw [Nat.mul_mod] at hp
    rw [Nat.add_mod]
    rcases hx4 with hx | hx <;> rcases hy4 with hy | hy <;> simp_all
  · intro he
    subst y
    have hzero : (x + x) % 4 = 0 := by
      have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
      rw [Nat.mul_mod] at hp
      rcases hx4 with hx | hx <;> simp_all
    omega

/-- A factorization of `4*n-1` gives two variable rows above a single box.
Ordering the factors can identify at most two divisors. -/
theorem four_mul_sub_one_divisor_lower_bound {n : ℕ} (hn : 0 < n) :
    (4 * n - 1).divisors.card ≤ 2 * Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  let N := 4 * n - 1
  let A := N.divisors
  let T := {μ : YoungDiagram | subdiagramCount μ = n}
  let : Finite T := (subdiagramCount_fiber_finite n).to_subtype
  let e (d : {d // d ∈ A}) := N / d.val
  let x (d : {d // d ∈ A}) := min d.val (e d)
  let y (d : {d // d ∈ A}) := max d.val (e d)
  let b (d : {d // d ∈ A}) := (x d - 1) / 2
  let a (d : {d // d ∈ A}) := (x d + y d) / 4 - 1
  let μ (d : {d // d ∈ A}) := fromRows [a d,b d,1]
  have hp (d : {d // d ∈ A}) : x d * y d = N := by
    have he : d.val * e d = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.property)
    dsimp only [x,y]
    by_cases hh : d.val ≤ e d
    · simpa only [min_eq_left hh, max_eq_right hh] using he
    · have hh' := (lt_of_not_ge hh).le
      simpa only [min_eq_right hh', max_eq_left hh', mul_comm (e d)] using he
  have hpar (d : {d // d ∈ A}) : x d % 2 = 1 ∧ y d % 2 = 1 ∧
      (x d + y d) % 4 = 0 ∧ x d ≠ y d := odd_factor_pair_sum_mod_four hn (hp d)
  have hle (d : {d // d ∈ A}) : x d ≤ y d := (min_le_left _ _).trans (le_max_left _ _)
  have hb (d : {d // d ∈ A}) : 2 * b d + 1 = x d := by
    have ho := (hpar d).1
    dsimp only [b]
    omega
  have ha (d : {d // d ∈ A}) : 4 * (a d + 1) = x d + y d := by
    obtain ⟨hoddx, hoddy, hsum, _⟩ := hpar d
    dsimp only [a]
    omega
  have hfit (d : {d // d ∈ A}) : b d ≤ a d := by
    obtain ⟨hoddx, hoddy, _, hne⟩ := hpar d
    have hxy := hle d
    have hbr := hb d
    have har := ha d
    omega
  have hc (d : {d // d ∈ A}) : subdiagramCount (μ d) = n := by
    have hC : subdiagramCount (μ d) + b d * (b d + 1) = (a d + 1) * x d := by
      have he := (three_rows_moments (a d) (b d) (hfit d)).1
      rwa [hb d] at he
    have he : 4 * subdiagramCount (μ d) + 4 * (b d * (b d + 1)) = (x d + y d) * x d := by
      have hh := congrArg (4 * ·) hC
      simpa only [Nat.mul_add, ← Nat.mul_assoc, ha d] using hh
    have hsq : x d * x d = 4 * (b d * (b d + 1)) + 1 := by rw [← hb d]; ring
    have hp' : x d * y d + 1 = 4 * n := by rw [hp]; dsimp [N]; omega
    nlinarith only [he, hsq, hp']
  let orient (d : {d // d ∈ A}) : Bool := decide (d.val ≤ e d)
  let emit (d : {d // d ∈ A}) : Bool × T := (orient d, ⟨μ d, hc d⟩)
  have hrec (d : {d // d ∈ A}) : (if orient d then x d else y d) = d.val := by
    by_cases he : d.val ≤ e d
    · simp [orient, x, he]
    · simp [orient, y, he, max_eq_left (Nat.le_of_not_ge he)]
  have hrow (d : {d // d ∈ A}) : (dropFirstRow (μ d)).rowLen 0 = b d := by
    have he : fromRows [a d,b d,1] = prependRow (a d) (fromRows [b d,1])
        (by simpa only [rowLen_fromRows_cons] using hfit d) := by
      change prependRow (a d) (capWidth (a d) (fromRows [b d,1])) _ = _
      congr 1
      exact capWidth_eq_self (by simpa only [rowLen_fromRows_cons] using hfit d)
    change (dropFirstRow (fromRows [a d,b d,1])).rowLen 0 = b d
    rw [he, dropFirstRow_prependRow, rowLen_fromRows_cons]
  have hinj : Function.Injective emit := by
    intro u v h
    have ho : orient u = orient v := congrArg Prod.fst h
    have hμ : μ u = μ v := congrArg (fun p : Bool × T => p.2.val) h
    have hB := congrArg (fun τ : YoungDiagram => (dropFirstRow τ).rowLen 0) hμ
    rw [hrow u, hrow v] at hB
    have hA := congrArg (fun τ : YoungDiagram => τ.rowLen 0) hμ
    dsimp only [μ] at hA
    simp only [rowLen_fromRows_cons] at hA
    have hX : x u = x v := by rw [← hb u, ← hb v, hB]
    have hY : y u = y v := by
      have hleft := ha u
      have hright := ha v
      rw [hA, hX] at hleft
      omega
    apply Subtype.ext
    rw [← hrec u, ← hrec v, ho, hX, hY]
  have hcard := Nat.card_le_card_of_injective emit hinj
  rwa [Nat.card_eq_fintype_card (α := {d // d ∈ A}), Fintype.card_coe, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_coe_set_eq] at hcard

private theorem card_divisors_le_card_divisors_pow_sub_one {b m : ℕ} (hb : 1 < b) (hm : 0 < m) :
    m.divisors.card ≤ (b ^ m - 1).divisors.card := by
  apply Finset.card_le_card_of_injOn (fun d : ℕ => b ^ d - 1)
  · intro d hd
    rw [Finset.mem_coe] at hd ⊢
    have hlt := Nat.lt_pow_self (n := m) hb
    exact Nat.mem_divisors.mpr ⟨Nat.pow_sub_one_dvd_pow_sub_one b (Nat.dvd_of_mem_divisors hd), by omega⟩
  · intro d _ e _ he
    change b ^ d - 1 = b ^ e - 1 at he
    apply Nat.pow_right_injective hb
    change b ^ d = b ^ e
    have hd : 1 ≤ b ^ d := pow_pos (Nat.zero_lt_one.trans hb) _
    have he' : 1 ≤ b ^ e := pow_pos (Nat.zero_lt_one.trans hb) _
    omega

/-- At a dyadic power the divisors of the exponent already give a pointwise lower bound. -/
theorem exponent_divisor_lower_bound_at_two_pow {e : ℕ} (he : 2 ≤ e) :
    e.divisors.card ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2 ^ e} := by
  have hn : 3 ≤ 2 ^ e :=
    (show 3 ≤ (2 : ℕ) ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) he)
  exact (card_divisors_le_card_divisors_pow_sub_one (b := 2) (by decide) (by omega)).trans
    ((Nat.le_add_right _ _).trans (shifted_divisor_lower_bound hn))

/-- A further bound at every dyadic power comes from the divisors of its exponent plus two. -/
theorem shifted_exponent_divisor_lower_bound_at_two_pow (e : ℕ) :
    (e + 2).divisors.card ≤ 2 * Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2 ^ e} := by
  have h := four_mul_sub_one_divisor_lower_bound (n := 2 ^ e) (by positivity)
  rw [show 4 * 2 ^ e = 2 ^ (e + 2) by rw [pow_add, mul_comm]; rfl] at h
  exact (card_divisors_le_card_divisors_pow_sub_one (by decide : 1 < (2 : ℕ)) (by omega)).trans h

end ShiftedDivisors

section DyadicExponentRepresentations

private theorem exists_dyadic_tail (q d k : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hk : 0 < k) :
    let t := 1 + d * k
    let E := q * t + (d - 1)
    ∃ μ : YoungDiagram, subdiagramCount μ = 2 ^ t - 1 ∧
      tailMatches μ (2 ^ E) ∧ tailBase μ ≤ 2 ^ E := by
  let t := 1 + d * k
  let E := q * t + (d - 1)
  let m := 2 ^ t - 1
  let r := 2 ^ (d - 1)
  have ht2 : 2 ≤ t := by
    have hp := Nat.mul_pos hd hk
    dsimp [t]
    omega
  have hm : 1 < m := by
    have hle : 4 ≤ (2 : ℕ) ^ t := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ht2
    dsimp [m]
    omega
  have hmpow : m + 1 = 2 ^ t := by
    dsimp [m]
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2))]
  have hbase : 2 ^ t ≡ 1 [MOD m] := by
    have hzero : m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    simpa only [hmpow, zero_add] using hzero.add_right 1
  have hpow : 2 ^ E ≡ r [MOD m] := by
    dsimp only [E]
    rw [mul_comm q t, pow_add, pow_mul]
    simpa only [r, one_pow, one_mul] using (hbase.pow q).mul_right r
  have hs : 2 * r = 2 ^ d := by
    dsimp only [r]
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hminus : m - 1 = 2 * ((2 : ℕ) ^ (d * k) - 1) := by
    dsimp only [m, t]
    rw [pow_add, pow_one]
    have hp := Nat.pow_pos (n := d * k) (by decide : 0 < (2 : ℕ))
    omega
  have hdvd : (2 * r - 1) ∣ m - 1 := by
    rw [hs, hminus]
    exact (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right d k)).mul_left 2
  let R := integerResidueProfile ((2 ^ E : ℕ) : ℤ)
  have hR : R.value m = r % m := by
    change ((↑(2 ^ E : ℕ) % (m : ℤ)).toNat) = _
    rw [← Int.natCast_mod, Int.toNat_natCast]
    exact hpow
  obtain ⟨μ, he, hr⟩ := exists_matching_hook_of_integer_period R hm (by dsimp [r]; positivity) hdvd hR
  have hmatch : tailMatches μ (2 ^ E) := by
    change profileMatches (integerResidueProfile ((2 ^ E : ℕ) : ℤ)) μ at hr
    rw [profileMatches_integer_iff, Int.natCast_modEq_iff] at hr
    exact hr
  refine ⟨μ, he, hmatch, ?_⟩
  have hw := rowLen_succ_le_subdiagramCount μ
  have hh := rowLen_succ_le_subdiagramCount μ.transpose
  rw [YoungDiagram.rowLen_transpose, subdiagramCount_transpose, he] at hh
  rw [he] at hw
  have hwidth : tailWidth μ ≤ m + 1 := max_le (by omega) (by omega)
  have htail := subdiagramCount_prependRow_add_firstRowSum μ (tailWidth_le μ)
  change tailBase μ + firstRowSum μ = (tailWidth μ + 1) * subdiagramCount μ at htail
  rw [he] at htail
  have hmprod : (m + 2) * m + 1 = 2 ^ (2 * t) := by
    rw [mul_comm 2 t, pow_mul, ← hmpow]
    ring
  have hE : 2 * t ≤ E := (Nat.mul_le_mul_right t hq).trans (Nat.le_add_right _ _)
  calc
    tailBase μ ≤ (tailWidth μ + 1) * m := by omega
    _ ≤ (m + 2) * m := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 ^ (2 * t) := by omega
    _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE

private theorem dyadic_representation_recovers {q d k E : ℕ} (hd : 0 < d) (hk : 0 < k)
    (he : E = q * (1 + d * k) + (d - 1)) :
    E / (1 + d * k) = q ∧ E % (1 + d * k) + 1 = d := by
  have hlt : d - 1 < 1 + d * k := by
    have hh : d ≤ d * k := by
      simpa only [mul_one] using Nat.mul_le_mul_left d (show 1 ≤ k from hk)
    omega
  have hpos : 0 < 1 + d * k := by omega
  constructor
  · rw [he, Nat.add_comm (q * (1 + d*k)) (d - 1), Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  · rw [he, Nat.add_comm (q * (1 + d*k)) (d - 1), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hd]

/-- Each distinct representation of the exponent as `q*(1+d*k)+(d-1)` with
`q ≥ 2` and `d,k ≥ 1` gives a distinct wide diagram and its transpose. -/
theorem twice_card_dyadic_exponent_representations_le (E : ℕ) (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ z ∈ S, 2 ≤ z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧
      E = z.1 * (1 + z.2.1 * z.2.2) + (z.2.1 - 1)) :
    2 * S.card ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2 ^ E} := by
  let J := {z // z ∈ S}
  let t (z : J) := 1 + z.val.2.1 * z.val.2.2
  have hex (z : J) : ∃ μ : YoungDiagram, subdiagramCount μ = 2 ^ t z - 1 ∧
      tailMatches μ (2 ^ E) ∧ tailBase μ ≤ 2 ^ E := by
    obtain ⟨hq, hd, hk, he⟩ := hS _ z.property
    rw [he]
    exact exists_dyadic_tail _ _ _ hq hd hk
  choose μ hμ using hex
  let wide (z : J) := extendTail (2 ^ E) (μ z)
  have hinj : Function.Injective wide := by
    intro u v h
    have he : μ u = μ v := by
      have hh := congrArg dropFirstRow h
      simpa only [wide, extendTail, dropFirstRow_prependRow] using hh
    have hpow : (2 : ℕ) ^ t u = 2 ^ t v := by
      have hh := congrArg subdiagramCount he
      rw [(hμ u).1, (hμ v).1] at hh
      have hu := Nat.pow_pos (n := t u) (by decide : 0 < (2 : ℕ))
      have hv := Nat.pow_pos (n := t v) (by decide : 0 < (2 : ℕ))
      omega
    have ht := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hpow
    obtain ⟨_, hdu, hku, heu⟩ := hS _ u.property
    obtain ⟨_, hdv, hkv, hev⟩ := hS _ v.property
    obtain ⟨hqu, hru⟩ := dyadic_representation_recovers hdu hku heu
    obtain ⟨hqv, hrv⟩ := dyadic_representation_recovers hdv hkv hev
    change E / t u = u.val.1 at hqu
    change E / t v = v.val.1 at hqv
    change E % t u + 1 = u.val.2.1 at hru
    change E % t v + 1 = v.val.2.1 at hrv
    rw [ht] at hqu hru
    have hq := hqu.symm.trans hqv
    have hd := hru.symm.trans hrv
    have hk : u.val.2.2 = v.val.2.2 := by
      dsimp only [t] at ht
      rw [hd] at ht
      exact Nat.eq_of_mul_eq_mul_left hdv (Nat.add_left_cancel ht)
    apply Subtype.ext
    exact Prod.ext hq (Prod.ext hd hk)
  have hcount := twice_card_le_subdiagramCount_fiber wide
    (fun z => extendTail_count (hμ z).2.2 (hμ z).2.1)
    (fun z => extendTail_wide (2 ^ E) (μ z)) hinj
  rwa [Nat.card_eq_fintype_card (α := J), Fintype.card_coe] at hcount

/-- The positive cubic representations of `E + 1` with first coordinate at least two. -/
def dyadicCubicRepresentations (E : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {z | 2 ≤ z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ E + 1 = z.1 + z.2.1 + z.1 * z.2.1 * z.2.2}

private theorem dyadicCubicRepresentations_finite (E : ℕ) : (dyadicCubicRepresentations E).Finite := by
  let box := (Finset.range (E + 1)) ×ˢ ((Finset.range (E + 1)) ×ˢ (Finset.range (E + 1)))
  classical
  let U := box.filter (· ∈ dyadicCubicRepresentations E)
  have he : (U : Set (ℕ × ℕ × ℕ)) = dyadicCubicRepresentations E := by
    ext ⟨q,d,k⟩
    simp only [U, box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨And.right, ?_⟩
    rintro ⟨hq, hd, hk, h⟩
    change 2 ≤ q at hq
    change 0 < d at hd
    change 0 < k at hk
    change E + 1 = q + d + q*d*k at h
    have hl : k ≤ q*d*k := by
      simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ q*d from Nat.mul_pos (by omega) hd)
    exact ⟨⟨by omega, by omega, by omega⟩, hq, hd, hk, h⟩
  exact he ▸ Finset.finite_toSet U

/-- Positive solutions to the cubic equation on the exponent provide a
pointwise lower bound at powers of two. -/
theorem twice_ncard_dyadic_cubic_representations_le (E : ℕ) :
    2 * Set.ncard {z : ℕ × ℕ × ℕ | 2 ≤ z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧
      E + 1 = z.1 + z.2.1 + z.1 * z.2.1 * z.2.2} ≤
      Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2 ^ E} := by
  change 2 * (dyadicCubicRepresentations E).ncard ≤ _
  have hfin := dyadicCubicRepresentations_finite E
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let U := hfin.toFinset
  apply twice_card_dyadic_exponent_representations_le E U
  intro z hz
  obtain ⟨hq, hd, hk, h⟩ := hfin.mem_toFinset.mp hz
  refine ⟨hq, hd, hk, ?_⟩
  have he' : z.1 * (1 + z.2.1 * z.2.2) = z.1 + z.1 * z.2.1 * z.2.2 := by ring
  rw [he']
  omega

/-- Divisors of the odd part of the preceding exponent give a third bound
for the multiplicities at powers of two. -/
theorem oddpart_pred_exponent_divisor_lower_bound_at_two_pow {E : ℕ} (hE : 2 ≤ E) :
    2 * ((ordCompl[2] (E - 1)).divisors.card - 1) ≤
      Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2 ^ E} := by
  classical
  let D := (ordCompl[2] (E - 1)).divisors
  let S := D.erase 1
  let f (j : ℕ) : ℕ × ℕ × ℕ := (2, (E - 1) / j, (j - 1) / 2)
  have hodd (j : ℕ) (hj : j ∈ S) : 2 * ((j - 1) / 2) + 1 = j ∧ 1 < j := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    have hp := Nat.pos_of_mem_divisors hmem
    have he : (E - 1) ≠ 0 := by omega
    have h2 : ¬ 2 ∣ j := fun ht => (Nat.not_dvd_ordCompl Nat.prime_two he)
      (ht.trans (Nat.dvd_of_mem_divisors hmem))
    have hm : j % 2 = 1 := by
      by_contra hh
      exact h2 (Nat.dvd_of_mod_eq_zero (by omega))
    exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn f S := by
    intro i hi j hj h
    have hk : (i - 1) / 2 = (j - 1) / 2 := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h
    have hi' := (hodd i hi).1
    have hj' := (hodd j hj).1
    omega
  have hc : (S.image f).card = D.card - 1 := by
    rw [Finset.card_image_of_injOn hinj]
    have hD : 1 ∈ D := Nat.one_mem_divisors.mpr
      (Nat.ordCompl_pos 2 (by omega : E - 1 ≠ 0)).ne'
    exact Finset.card_erase_of_mem hD
  have h := twice_card_dyadic_exponent_representations_le E (S.image f) (by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    let d := (E - 1) / j
    let k := (j - 1) / 2
    have hj' := (Finset.mem_erase.mp hj).2
    have he : j * d = E - 1 :=
      Nat.mul_div_cancel' ((Nat.dvd_of_mem_divisors hj').trans (Nat.ordCompl_dvd (E - 1) 2))
    have hd : 0 < d := by
      by_contra hneg
      simp only [Nat.eq_zero_of_not_pos hneg, mul_zero] at he
      omega
    have hkRep : 2 * k + 1 = j := (hodd j hj).1
    have hk : 0 < k := by
      have := (hodd j hj).2
      omega
    change 2 ≤ 2 ∧ 0 < d ∧ 0 < k ∧ E = 2 * (1 + d * k) + (d - 1)
    refine ⟨le_rfl, hd, hk, ?_⟩
    calc
      E = j * d + 1 := by omega
      _ = 2 * (1 + d * k) + (d - 1) := by
        rw [← hkRep]
        calc
          (2 * k + 1) * d + 1 = 2 * (d * k) + d + 1 := by ring
          _ = _ := by omega)
  rwa [hc] at h

end DyadicExponentRepresentations

section CubicFibers

private theorem colLen_extendCol_zero (μ : YoungDiagram) (b : ℕ) :
    (extendCol μ b).colLen 0 = μ.colLen 0 + b := by
  rw [extendCol, YoungDiagram.colLen_transpose, extendRow, rowLen_prependRow,
    YoungDiagram.rowLen_transpose]

private theorem rowLen_two_rows_extended_arms_one {u : ℕ} (hu : 0 < u) (a b : ℕ) :
    (extendRow (extendCol (fromRows [u,u]) b) a).rowLen 1 = u := by
  apply eq_of_lt_iff_lt
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_extendRow, mem_extendCol]
  have hcell : (1, j) ∈ fromRows [u,u] ↔ j < u := by
    change (1, j) ∈ fromRows (List.replicate 2 u) ↔ j < u
    rw [mem_replicated_rows, and_iff_right (by decide : 1 < 2)]
  simp only [hcell, one_ne_zero, false_and, or_false]
  constructor
  · rintro (hj | ⟨rfl, _⟩)
    · exact hj
    · exact hu
  · exact Or.inl

private theorem colLen_two_rows_extended_arms_zero {u : ℕ} (hu : 0 < u) (a b : ℕ) :
    (extendRow (extendCol (fromRows [u,u]) b) a).colLen 0 = 2 + b := by
  apply eq_of_lt_iff_lt
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_extendRow, YoungDiagram.mem_iff_lt_colLen,
    colLen_extendCol_zero]
  have height : (fromRows [u,u]).colLen 0 = 2 := colLen_replicated_rows u 2 hu
  rw [height]
  exact or_iff_left_of_imp fun h => h.1 ▸ (by omega)

private theorem subdiagramCount_cubic_arms {u v L : ℕ} (hu : 0 < u) (huv : u < v)
    (hodd : (u + v) % 2 = 1) (hL : 0 < L) :
    2 * subdiagramCount
      (extendRow (extendCol (fromRows [u,u]) (L - 1)) ((v - u - 1) / 2)) =
      1 + u + v + u * v * L := by
  rw [subdiagramCount_two_rows_extended_arms u hu,
    show u + 1 + 2 * ((v - u - 1) / 2) = v by omega,
    show u + 1 + u * (L - 1) = 1 + u * L by
      calc
        u + 1 + u * (L - 1) = 1 + u * ((L - 1) + 1) := by ring
        _ = 1 + u * L := by rw [Nat.sub_add_cancel hL]]
  ring

/-- The solutions to `2*n = 1 + u + v + u*v*L` with ordered positive `u,v`
of opposite parity and positive `L`. -/
def cubicArmRepresentations (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {z | 0 < z.1 ∧ z.1 < z.2.1 ∧ (z.1 + z.2.1) % 2 = 1 ∧ 0 < z.2.2 ∧
    2 * n = 1 + z.1 + z.2.1 + z.1 * z.2.1 * z.2.2}

private noncomputable def cubicArmDiagram (u v L : ℕ) : YoungDiagram :=
  extendRow (extendCol (fromRows [u,u]) (L - 1)) ((v - u - 1) / 2)

private theorem cubicArmDiagram_rowLen_zero {u v L : ℕ} (hu : 0 < u) :
    (cubicArmDiagram u v L).rowLen 0 = u + (v - u - 1) / 2 := by
  rw [cubicArmDiagram, rowLen_extend_arms_of_pos _ _ _ (by simpa), rowLen_fromRows_cons]

private theorem cubicArmDiagram_rowLen_two (u v L : ℕ) : (cubicArmDiagram u v L).rowLen 2 ≤ 1 := by
  by_contra! h
  have hc : (2, 1) ∈ cubicArmDiagram u v L := YoungDiagram.mem_iff_lt_rowLen.mpr h
  have hcore : (2, 1) ∉ fromRows [u,u] := by
    intro hcell
    have hrep : (2, 1) ∈ fromRows (List.replicate 2 u) := hcell
    exact (lt_irrefl 2) (mem_replicated_rows.mp hrep).1
  simp [cubicArmDiagram, mem_extendRow, mem_extendCol, hcore] at hc

private theorem eq_of_top_two_rows_first_col {μ ν : YoungDiagram}
    (h0 : μ.rowLen 0 = ν.rowLen 0) (h1 : μ.rowLen 1 = ν.rowLen 1)
    (hh : μ.colLen 0 = ν.colLen 0) (hμ : μ.rowLen 2 ≤ 1) (hν : ν.rowLen 2 ≤ 1) : μ = ν := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  by_cases hj : j = 0
  · subst j
    simp only [YoungDiagram.mem_iff_lt_colLen, hh]
  by_cases hi0 : i = 0
  · subst i
    simp only [YoungDiagram.mem_iff_lt_rowLen, h0]
  by_cases hi1 : i = 1
  · subst i
    simp only [YoungDiagram.mem_iff_lt_rowLen, h1]
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  have hbμ := μ.rowLen_anti 2 i (by omega)
  have hbν := ν.rowLen_anti 2 i (by omega)
  omega

/-- The cubic representations count the diagrams with a nonempty second row
and at most one column below the second row. -/
theorem subdiagramCount_cubic_arm_fiber_eq (n : ℕ) :
    Set.ncard {μ : YoungDiagram | subdiagramCount μ = n ∧ 0 < μ.rowLen 1 ∧ μ.rowLen 2 ≤ 1} =
      (cubicArmRepresentations n).ncard := by
  let T := {μ : YoungDiagram | subdiagramCount μ = n ∧ 0 < μ.rowLen 1 ∧ μ.rowLen 2 ≤ 1}
  let J := cubicArmRepresentations n
  let f (z : J) : T := ⟨cubicArmDiagram z.val.1 z.val.2.1 z.val.2.2, by
    obtain ⟨hu, huv, hodd, hL, hn⟩ := z.property
    refine ⟨?_, ?_, cubicArmDiagram_rowLen_two _ _ _⟩
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        ((subdiagramCount_cubic_arms hu huv hodd hL).trans hn.symm)
    · simpa only [cubicArmDiagram, rowLen_two_rows_extended_arms_one hu] using hu⟩
  have hinj : Function.Injective f := by
    intro s t h
    obtain ⟨hsu, hsup, hso, hsL, _⟩ := s.property
    obtain ⟨htu, htup, hto, htL, _⟩ := t.property
    have he : cubicArmDiagram s.val.1 s.val.2.1 s.val.2.2 =
        cubicArmDiagram t.val.1 t.val.2.1 t.val.2.2 := congrArg Subtype.val h
    have hu : s.val.1 = t.val.1 := by
      simpa only [cubicArmDiagram, rowLen_two_rows_extended_arms_one hsu,
        rowLen_two_rows_extended_arms_one htu] using congrArg (fun ν : YoungDiagram => ν.rowLen 1) he
    have hv : s.val.2.1 = t.val.2.1 := by
      have hh := congrArg (fun ν : YoungDiagram => ν.rowLen 0) he
      rw [cubicArmDiagram_rowLen_zero hsu, cubicArmDiagram_rowLen_zero htu] at hh
      omega
    have hL : s.val.2.2 = t.val.2.2 := by
      have hh := congrArg (fun ν : YoungDiagram => ν.colLen 0) he
      rw [cubicArmDiagram, cubicArmDiagram, colLen_two_rows_extended_arms_zero hsu,
        colLen_two_rows_extended_arms_zero htu] at hh
      omega
    exact Subtype.ext (Prod.ext hu (Prod.ext hv hL))
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨hc, hu, hthin⟩ := y.property
    let u := y.val.rowLen 1
    let w := y.val.rowLen 0
    let v := 2 * w + 1 - u
    let L := y.val.colLen 0 - 1
    have huw : u ≤ w := y.val.rowLen_anti 0 1 (by decide)
    have hh : 1 < y.val.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr hu : (1, 0) ∈ y.val)
    have huv : u < v := by dsimp [v]; omega
    have hodd : (u + v) % 2 = 1 := by dsimp [v]; omega
    have hL : 0 < L := by dsimp [L]; omega
    have he : cubicArmDiagram u v L = y.val := by
      apply eq_of_top_two_rows_first_col
      · rw [cubicArmDiagram_rowLen_zero hu]
        change u + (v - u - 1) / 2 = w
        dsimp only [v]
        omega
      · exact rowLen_two_rows_extended_arms_one hu _ _
      · rw [cubicArmDiagram, colLen_two_rows_extended_arms_zero hu]
        dsimp only [L]
        omega
      · exact cubicArmDiagram_rowLen_two _ _ _
      · exact hthin
    have hf : 2 * n = 1 + u + v + u * v * L := by
      have h := subdiagramCount_cubic_arms hu huv hodd hL
      change 2 * subdiagramCount (cubicArmDiagram u v L) = _ at h
      rwa [he, hc] at h
    exact ⟨⟨(u,v,L), hu, huv, hodd, hL, hf⟩, Subtype.ext he⟩
  simpa only [Nat.card_coe_set_eq] using (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

/-- The cubic representations give a pointwise lower bound for the full fiber. -/
theorem ncard_cubic_arm_representations_le (n : ℕ) :
    (cubicArmRepresentations n).ncard ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  rw [← subdiagramCount_cubic_arm_fiber_eq]
  exact Set.ncard_le_ncard (fun _ h => h.1) (subdiagramCount_fiber_finite n)

/-- Ordinary cubic arm representations also give two distinct diagrams apiece at
`2^(2*n-2)`. Swapping their first two coordinates puts them in the required order. -/
theorem twice_ncard_cubic_arm_representations_le_dyadic {n : ℕ} (hn : 0 < n) :
    2 * (cubicArmRepresentations n).ncard ≤
      Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2 ^ (2 * n - 2)} := by
  let swap (z : ℕ × ℕ × ℕ) := (z.2.1, z.1, z.2.2)
  have hinj : Function.Injective swap :=
    (show Function.Involutive swap from fun _ => rfl).injective
  have hc : (cubicArmRepresentations n).ncard ≤ (dyadicCubicRepresentations (2*n-2)).ncard := by
    apply Set.ncard_le_ncard_of_injOn swap _ hinj.injOn (dyadicCubicRepresentations_finite _)
    intro z hz
    obtain ⟨hu, huv, _, hL, he⟩ := hz
    change 2 ≤ z.2.1 ∧ 0 < z.1 ∧ 0 < z.2.2 ∧
      (2*n-2)+1 = z.2.1 + z.1 + z.2.1*z.1*z.2.2
    refine ⟨by omega, hu, hL, ?_⟩
    rw [add_comm z.2.1 z.1, mul_comm z.2.1 z.1]
    omega
  exact (Nat.mul_le_mul_left 2 hc).trans (twice_ncard_dyadic_cubic_representations_le _)

end CubicFibers

section CubicPowerCofactors

private theorem cubicArmRepresentations_finite (n : ℕ) : (cubicArmRepresentations n).Finite := by
  let S := {a : ℕ | a ≤ 2*n}
  have hS : S.Finite := Set.finite_le_nat _
  apply (hS.prod (hS.prod hS)).subset
  rintro ⟨u,v,L⟩ ⟨hu,huv,hpar,hL,h⟩
  have hv : 0 < v := hu.trans huv
  have hprod : L ≤ u*v*L := Nat.le_mul_of_pos_left _ (Nat.mul_pos hu hv)
  change 2*n = 1+u+v+u*v*L at h
  show u ≤ 2*n ∧ v ≤ 2*n ∧ L ≤ 2*n
  omega

private theorem exists_power_cofactor_cubic_parameters
    {A e D m : ℕ} (hA : 1 < A) (hD : 0 < D)
    (hm : 0 < m) (he : 2*m < e) (hco : A^m-1 ∣ D-1) :
    ∃ j L : ℕ, 0 < j ∧ 0 < L ∧
      D*A^e = A^j+A^j*(A^m-1)+A^j*(A^j*(A^m-1))*L := by
  let j := (e-1)%m+1
  let k := m+j
  have hj : j ≤ m := Nat.succ_le_of_lt (Nat.mod_lt _ hm)
  have hk : k < e := by dsimp only [k]; omega
  have hke : m ∣ e-k := by
    have hsplit := Nat.mod_add_div (e-1) m
    refine ⟨(e-1)/m-1,?_⟩
    have hs : 0 < (e-1)/m := Nat.div_pos (by omega) hm
    have hmul : m*((e-1)/m-1)+m = m*((e-1)/m) := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    dsimp only [k,j]
    omega
  let P := A^m
  have hAp : 0 < A := by omega
  have hP : 2 ≤ P := by
    have hle := Nat.pow_le_pow_right hAp (show 1 ≤ m from hm)
    rw [pow_one] at hle
    exact (show 2 ≤ A from hA).trans hle
  have hPm : 0 < P-1 := by omega
  have hPmod : P ≡ 1 [MOD P-1] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ P)).mpr dvd_rfl).symm
  have hpmod : A^(e-k) ≡ 1 [MOD P-1] := by
    obtain ⟨q,hq⟩ := hke
    rw [hq,pow_mul]
    simpa only [P,one_pow] using hPmod.pow q
  have hDmod : D ≡ 1 [MOD P-1] :=
    ((Nat.modEq_iff_dvd' hD).mpr hco).symm
  have hmod : D*A^(e-k) ≡ 1 [MOD P-1] := by
    simpa only [one_mul] using hDmod.mul hpmod
  have hbig : 1 < D*A^(e-k) := by
    have ha := Nat.pow_le_pow_right hAp (show 1 ≤ e-k by omega)
    rw [pow_one] at ha
    exact lt_of_lt_of_le (by omega : 1 < A) (ha.trans (Nat.le_mul_of_pos_left _ hD))
  obtain ⟨Y,hY⟩ := (Nat.modEq_iff_dvd' hbig.le).mp hmod.symm
  have hYp : 0 < Y := by
    by_contra! hbad
    rw [Nat.eq_zero_of_le_zero hbad,mul_zero] at hY
    omega
  let B := A^j
  let L := A^(m-j)*Y
  have hsum : B+B*(P-1)=A^k := by
    calc
      _ = B*((P-1)+1) := by ring
      _ = _ := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ P)]
        dsimp only [B,P,k]
        rw [← pow_add,add_comm j m]
  have hterm : B*(B*(P-1))*L = A^k*((P-1)*Y) := by
    have hPP : B*A^(m-j)=P := by dsimp only [B,P]; rw [← pow_add, Nat.add_sub_of_le hj]
    have hBP : B*P=A^k := by dsimp only [B,P,k]; rw [← pow_add, add_comm j m]
    calc
      _ = (B*(B*A^(m-j)))*((P-1)*Y) := by dsimp only [L]; ring
      _ = _ := by rw [hPP,hBP]
  have hsumterm : A^k+A^k*((P-1)*Y) = D*A^e := by
    rw [← hY,← mul_one_add]
    have hs : 1+(D*A^(e-k)-1) = D*A^(e-k) := by omega
    rw [hs,← mul_left_comm D,← pow_add,Nat.add_sub_of_le hk.le]
  refine ⟨j,L,Nat.succ_pos _,Nat.mul_pos (pow_pos hAp _) hYp,?_⟩
  change D*A^e = B+B*(P-1)+B*(B*(P-1))*L
  rw [hsum,hterm,hsumterm]

private theorem ncard_ge_of_power_cofactor_parameters {A e D : ℕ} (hA : 1 < A)
    (hD : 0 < D) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ 2*m < e ∧ A^m-1 ∣ D-1)
    (T : Set (ℕ × ℕ × ℕ)) (hT : T.Finite)
    (hrep : ∀ (m j L : ℕ), 0 < m → 0 < j → 0 < L →
      D*A^e = A^j+A^j*(A^m-1)+A^j*(A^j*(A^m-1))*L →
      (A^j,A^j*(A^m-1),L) ∈ T) : S.card ≤ T.ncard := by
  classical
  have hex (m : (S : Set ℕ)) : ∃ j L, (A^j,A^j*(A^m.val-1),L) ∈ T := by
    obtain ⟨hm,he,hco⟩ := hS m.val m.property
    obtain ⟨j,L,hj,hL,h⟩ := exists_power_cofactor_cubic_parameters hA hD hm he hco
    exact ⟨j,L,hrep m.val j L hm hj hL h⟩
  choose j L h using hex
  let f (m : (S : Set ℕ)) : T := ⟨(A^(j m),A^(j m)*(A^m.val-1),L m),h m⟩
  have hf : Function.Injective f := by
    intro a b he
    have hpair := congrArg Subtype.val he
    have hu : A^(j a)=A^(j b) := congrArg Prod.fst hpair
    have hv : A^(j a)*(A^a.val-1)=A^(j b)*(A^b.val-1) := congrArg (fun z => z.2.1) hpair
    rw [← hu] at hv
    have hv' := Nat.eq_of_mul_eq_mul_left (pow_pos (show 0 < A by omega) _) hv
    have ha : 0 < A^a.val := pow_pos (by omega) _
    have hb : 0 < A^b.val := pow_pos (by omega) _
    have heq : A^a.val = A^b.val := by omega
    exact Subtype.ext (Nat.pow_right_injective hA heq)
  let : Finite T := hT.to_subtype
  simpa only [Nat.card_coe_set_eq,Set.ncard_coe_finset] using Nat.card_le_card_of_injective f hf

/-- Each qualifying exponent supplies a distinct cubic representation. The
cofactor may vary with the input as long as it is one modulo the selected
base-power shifts. -/
theorem cubicArmRepresentations_ge_of_power_cofactor {n A e D : ℕ}
    (hA : Odd A) (hA3 : 3 ≤ A) (hD : 0 < D) (hn : 2*n = D*A^e+1)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ 2*m < e ∧ A^m-1 ∣ D-1) :
    S.card ≤ (cubicArmRepresentations n).ncard := by
  apply ncard_ge_of_power_cofactor_parameters (by omega : 1 < A) hD S hS
    (cubicArmRepresentations n) (cubicArmRepresentations_finite n)
  intro m j L hm hj hL h
  let B := A^j
  let P := A^m
  have hAp : 0 < A := by omega
  have hBp : 0 < B := pow_pos hAp _
  have hP : 3 ≤ P := by
    have hle := Nat.pow_le_pow_right hAp (show 1 ≤ m from hm)
    rw [pow_one] at hle
    exact hA3.trans hle
  have hBC : B < B*(P-1) := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < P-1) hBp
  have hPodd : Odd P := hA.pow
  have hBodd : Odd B := hA.pow
  have hCeven : Even (B*(P-1)) := by
    have h2 : 2 ∣ P-1 := by
      obtain ⟨s,hs⟩ := hPodd
      exact ⟨s,by omega⟩
    exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_right h2 _)
  refine ⟨hBp,hBC,Nat.odd_iff.mp (hBodd.add_even hCeven),hL,?_⟩
  rw [hn,h]
  ring

/-- Power-cofactor decompositions of the exponent plus one give distinct
witnesses at dyadic count targets. The base of the exponent may be even. -/
theorem two_mul_card_le_fiber_of_exponent_power_cofactor {E A e D : ℕ}
    (hA : 1 < A) (hD : 0 < D) (hE : E+1 = D*A^e)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ 2*m < e ∧ A^m-1 ∣ D-1) :
    2*S.card ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2^E} := by
  have hcount : S.card ≤ (dyadicCubicRepresentations E).ncard := by
    apply ncard_ge_of_power_cofactor_parameters hA hD S hS
      (dyadicCubicRepresentations E) (dyadicCubicRepresentations_finite E)
    intro m j L hm hj hL h
    have hAp : 0 < A := by omega
    have hj' := Nat.pow_le_pow_right hAp (show 1 ≤ j from hj)
    have hm' := Nat.pow_le_pow_right hAp (show 1 ≤ m from hm)
    rw [pow_one] at hj' hm'
    refine ⟨(by omega : 2 ≤ A^j),Nat.mul_pos (pow_pos hAp _) (by omega),hL,hE.trans h⟩
  exact (Nat.mul_le_mul_left 2 hcount).trans (twice_ncard_dyadic_cubic_representations_le E)

/-- In particular the count `2^(A^e-1)` has multiplicity growing linearly in
`e`, uniformly over integer bases `A≥2`. -/
theorem dyadic_fiber_ge_of_power_exponent_sub_one {A e : ℕ} (hA : 1 < A) :
    2*((e-1)/2) ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2^(A^e-1)} := by
  have hpos : 0 < A^e := pow_pos (by omega : 0 < A) _
  let S := Finset.Icc 1 ((e-1)/2)
  have he := two_mul_card_le_fiber_of_exponent_power_cofactor hA (D := 1)
    (by decide) (by simp [Nat.sub_add_cancel hpos] : A^e-1+1=1*A^e) S
    (by intro m hm; obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hm; exact ⟨hm1,by omega,by simp⟩)
  simpa [S,Nat.card_Icc] using he

/-- All exponents of an odd base give a linear lower bound for the exact cubic
representations at the corresponding half-shifted power. -/
theorem cubicArmRepresentations_ge_of_odd_power {n A e : ℕ}
    (hA : Odd A) (hA3 : 3 ≤ A) (hn : 2*n = A^e+1) :
    (e-1)/2 ≤ (cubicArmRepresentations n).ncard := by
  let S := Finset.Icc 1 ((e-1)/2)
  have he := cubicArmRepresentations_ge_of_power_cofactor hA hA3
    (D := 1) (by decide) (by simpa only [one_mul] using hn) S
    (by intro m hm; obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hm; exact ⟨hm1,by omega,by simp⟩)
  simpa [S,Nat.card_Icc] using he


private theorem odd_power_half_predecessor_modEq_neg_one {M m : ℕ}
    (hM : 0 < M) (hm : Odd m) :
    ((((4*M-1)^m-1)/2:ℕ):ℤ) ≡ -1 [ZMOD (M:ℤ)] := by
  let A := 4*M-1
  have hA : (A:ℤ) ≡ -1 [ZMOD ((4*M:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    have he : A+1=4*M := Nat.sub_add_cancel (by omega)
    push_cast at he ⊢
    linarith
  have hpow : (A:ℤ)^m ≡ -1 [ZMOD ((4*M:ℕ):ℤ)] := by
    rw [← hm.neg_one_pow (α := ℤ)]
    exact hA.pow m
  have hdiv : 4*M ∣ A^m+1 := by
    have h := Int.modEq_iff_dvd.mp hpow.symm
    rw [show (A:ℤ)^m - -1 = ((A^m+1:ℕ):ℤ) by push_cast; ring] at h
    exact Int.natCast_dvd_natCast.mp h
  have hodd : Odd (A^m) := (show Odd A by exact ⟨2*M-1,by dsimp only [A]; omega⟩).pow
  have hp : 0 < A^m := by have := Nat.odd_iff.mp hodd; omega
  have hq : 2*((A^m-1)/2+1)=A^m+1 := by
    have := Nat.odd_iff.mp hodd
    omega
  obtain ⟨z,hz⟩ := hdiv
  have hprod : 2*((A^m-1)/2+1) = 2*(M*(2*z)) := by rw [hq,hz]; ring
  have hd : M ∣ (A^m-1)/2+1 := ⟨2*z, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hprod⟩
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  rw [← Int.natCast_one, sub_neg_eq_add, ← Int.natCast_add]
  exact Int.natCast_dvd_natCast.mpr hd

private theorem even_power_half_successor_modEq_one {M e : ℕ}
    (hM : 0 < M) (he : Even e) :
    (4*M-1)^e ≡ 1 [MOD M] ∧ ((4*M-1)^e+1)/2 ≡ 1 [MOD M] := by
  let A := 4*M-1
  have hA : (A:ℤ) ≡ -1 [ZMOD ((4*M:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    have heq : A+1=4*M := Nat.sub_add_cancel (by omega)
    push_cast at heq ⊢
    linarith
  have hpow : A^e ≡ 1 [MOD 4*M] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_pow,Nat.cast_one,he.neg_one_pow (α := ℤ)] using hA.pow e
  refine ⟨hpow.of_dvd (dvd_mul_left _ _),?_⟩
  have hp : 1 ≤ A^e := Nat.one_le_pow _ _ (by dsimp only [A]; omega)
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' hp).mp hpow.symm
  have heq : A^e+1 = 2*(1+2*M*z) := by
    calc
      _ = 1+(4*M)*z+1 := by omega
      _ = _ := by ring
  have hf : (A^e+1)/2=1+2*M*z := by omega
  rw [hf]
  exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1+2*M*z)).mpr (by
    rw [add_comm,Nat.add_sub_cancel]
    exact ⟨2*z,by ring⟩) |>.symm

/-- Every congruence class contains an explicit half-shifted cofactor family
with any prescribed number of distinct cubic representations. -/
theorem exists_cubic_half_power_cofactor_in_class {M : ℕ} (hM : 0 < M) (r K : ℕ) :
    ∃ A D E : ℕ, 3 ≤ A ∧ Odd A ∧ Odd D ∧ ∀ e ≥ E, Even e →
      let n := (D*A^e+1)/2
      n ≡ r [MOD M] ∧ K ≤ (cubicArmRepresentations n).ncard := by
  classical
  let A := 4*M-1
  have hA : Odd A := ⟨2*M-1,by dsimp only [A]; omega⟩
  have hA3 : 3 ≤ A := by dsimp only [A]; omega
  let S := (Finset.range K).image (fun j => 2*j+1)
  have hcard : S.card=K := by
    rw [Finset.card_image_of_injective,Finset.card_range]
    exact fun _ _ h => by omega
  let F (m : ℕ) := (A^m-1)/2
  let P := ∏ m ∈ S, F m ^ 2
  let D := 1+2*P*(r+M-1)
  have hD : Odd D := ⟨P*(r+M-1),by dsimp only [D]; ring⟩
  have hDpos : 0 < D := by dsimp only [D]; omega
  have hP : P ≡ 1 [MOD M] := by
    dsimp only [P]
    apply Nat.ModEq.prod_one
    intro m hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    have h := odd_power_half_predecessor_modEq_neg_one hM (show Odd (2*j+1) from ⟨j,rfl⟩)
    apply Int.natCast_modEq_iff.mp
    push_cast
    simpa only [neg_sq,one_pow] using h.pow 2
  refine ⟨A,D,4*K,hA3,hA,hD,?_⟩
  intro e he heven
  dsimp only
  let n := (D*A^e+1)/2
  have hodd := hD.mul (hA.pow (n := e))
  have hn : 2*n = D*A^e+1 := by have := Nat.odd_iff.mp hodd; dsimp only [n]; omega
  have hbound := cubicArmRepresentations_ge_of_power_cofactor hA hA3 hDpos hn S (by
    intro m hm
    have hFm : 2*F m = A^m-1 := by
      have h := Nat.odd_iff.mp (hA.pow (n := m))
      dsimp only [F]
      omega
    have hFd : F m ∣ P :=
      (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (Finset.dvd_prod_of_mem _ hm)
    have hDsub : D-1=2*P*(r+M-1) := by dsimp only [D]; omega
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hjK := Finset.mem_range.mp hj
    refine ⟨by omega,by omega,?_⟩
    rw [← hFm,hDsub]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left 2 hFd) _)
  rw [hcard] at hbound
  refine ⟨?_,hbound⟩
  have hAn : 2*((A^e+1)/2)=A^e+1 := by have := Nat.odd_iff.mp (hA.pow (n := e)); omega
  have heq : n = (A^e+1)/2 + A^e*P*(r+M-1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hn,Nat.mul_add,hAn]
    dsimp only [D]
    ring
  obtain ⟨ha,haf⟩ := even_power_half_successor_modEq_one hM heven
  change A^e ≡ 1 [MOD M] at ha
  change (A^e+1)/2 ≡ 1 [MOD M] at haf
  change n ≡ r [MOD M]
  rw [heq]
  have h := haf.add ((ha.mul hP).mul_right (r+M-1))
  simp only [mul_one,one_mul,show 1+(r+M-1)=r+M by omega] at h
  exact h.trans (by
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)).symm)

open Filter in
/-- The half-shifted powers of any odd base have linearly many cubic witnesses
as the exponent increases. -/
theorem tendsto_cubicArmRepresentations_along_half_odd_powers {A : ℕ}
    (hA : Odd A) (hA3 : 3 ≤ A) :
    Tendsto (fun e : ℕ => (cubicArmRepresentations ((A^e+1)/2)).ncard) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro K
  refine ⟨2*K+1,fun e he => (show K ≤ (e-1)/2 by omega).trans ?_⟩
  apply cubicArmRepresentations_ge_of_odd_power hA hA3
  have h := Nat.odd_iff.mp (hA.pow (n := e))
  omega

private theorem exists_large_cubic_fiber_in_class {M : ℕ} (hM : 0 < M) (r K B : ℕ) :
    ∃ n ≥ B, n ≡ r [MOD M] ∧ K ≤ (cubicArmRepresentations n).ncard := by
  obtain ⟨A,D,E,hA3,hA,hD,h⟩ := exists_cubic_half_power_cofactor_in_class hM r K
  let e := 2*(max (2*B) E)
  have heE : E ≤ e := by dsimp only [e]; omega
  let n := (D*A^e+1)/2
  have hn : B ≤ n := by
    have hB : 2*B ≤ e := by dsimp only [e]; omega
    have hpow : e < A^e := Nat.lt_pow_self (by omega)
    have hD' : 0 < D := by have := Nat.odd_iff.mp hD; omega
    have hle : A^e ≤ D*A^e := Nat.le_mul_of_pos_left _ hD'
    dsimp only [n]
    omega
  exact ⟨n,hn,h e heE ⟨max (2*B) E,by dsimp only [e]; ring⟩⟩

open Filter in
/-- Even the cubic family alone grows on a sequence approaching minus one for
which every bounded-period witness eventually has period at most five. -/
theorem exists_growing_cubic_fibers_with_moving_periods :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      Tendsto (fun B => (cubicArmRepresentations (f B)).ncard) atTop atTop ∧
      ∀ B b c L : ℕ, (b,c,L) ∈ cubicArmRepresentations (f B) →
        b*L+1 ≤ B → b*L+1 ≤ 5 := by
  choose f hf hmod hg using fun B =>
    exists_large_cubic_fiber_in_class (Nat.factorial_pos B) (B.factorial-1) B B
  refine ⟨f,?_,?_,?_⟩
  · exact tendsto_atTop_atTop.mpr fun k => ⟨k,fun B hB => hB.trans (hf B)⟩
  · exact tendsto_atTop_atTop.mpr fun k => ⟨k,fun B hB => hB.trans (hg B)⟩
  · intro B b c L h hB
    obtain ⟨hb,_,_,hL,he⟩ := h
    change 0 < L at hL
    change 2*f B=1+b+c+b*c*L at he
    let q := b*L+1
    have hq : q ∣ B.factorial := Nat.dvd_factorial (Nat.succ_pos _) hB
    have hmod' : f B+1 ≡ B.factorial [MOD B.factorial] := by
      have heq : B.factorial-1+1=B.factorial := Nat.sub_add_cancel (Nat.factorial_pos _)
      simpa only [heq] using (hmod B).add_right 1
    have hdiv : q ∣ f B+1 := hq.trans (Nat.modEq_zero_iff_dvd.mp (hmod'.trans (by simp)))
    have hsum : 2*(f B+1)=c*q+(b+3) := by dsimp only [q]; linear_combination he
    have hshift : q ∣ b+3 := by
      have hd := dvd_mul_of_dvd_right hdiv 2
      rw [hsum] at hd
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hd (dvd_mul_left q c)
    have hqle : b*L+1 ≤ b+3 := Nat.le_of_dvd (by omega) hshift
    by_cases h1 : L=1
    · have h2 : b+1 ∣ 2 := by
        rw [show q = b+1 by dsimp only [q]; rw [h1,mul_one]] at hshift
        have hh := Nat.dvd_sub hshift (dvd_refl (b+1))
        rwa [show b+3-(b+1)=2 by omega] at hh
      have hb2 := Nat.le_of_dvd (by decide) h2
      rw [h1,mul_one]
      omega
    · have hbL : 2*b ≤ b*L := by
        simpa only [mul_comm 2 b] using Nat.mul_le_mul_left b (show 2 ≤ L by omega)
      omega

end CubicPowerCofactors

section CubicPeriodObstruction

open scoped Nat

private theorem pow_two_mod_seven (a : ℕ) :
    (2 ^ a : ℕ) % 7 = 1 ∨ (2 ^ a : ℕ) % 7 = 2 ∨ (2 ^ a : ℕ) % 7 = 4 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem cubicArm_period_le_of_shift_divisibility {u L a d : ℕ}
    (hu : 0 < u) (hL : 0 < L) (hm : 1 + u * L = 2 ^ a * d)
    (hodd : d ∣ u + 2) (htwo : 0 < a → (2 ^ (a + 1) : ℕ) ∣ u + 7) :
    1 + u * L ≤ 28 := by
  have hdle : d ≤ u + 2 := Nat.le_of_dvd (by omega) hodd
  by_cases ha : a = 0
  · rw [ha, pow_zero, one_mul] at hm
    by_cases hL1 : L = 1
    · have hdu : d ∣ u + 1 := by simpa [hL1, add_comm] using (show d ∣ 1 + u * L from hm ▸ dvd_rfl)
      have hd1 : d ∣ 1 := by
        simpa using Nat.dvd_sub hodd hdu
      have he : d = 1 := Nat.dvd_one.mp hd1
      omega
    have hmul : 2 * u ≤ u * L := by
      simpa only [mul_comm 2 u] using Nat.mul_le_mul_left u (show 2 ≤ L by omega)
    omega
  have hap : 0 < a := by omega
  let A : ℕ := 2 ^ a
  let B : ℕ := 2 ^ (a + 1)
  have hAB : B = 2 * A := by dsimp [B,A]; rw [pow_succ']
  have hB_even : B % 2 = 0 := by omega
  have hB : 4 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ a + 1)
  have hBdvd : B ∣ u + 7 := htwo hap
  have hBle : B ≤ u + 7 := Nat.le_of_dvd (by omega) hBdvd
  have hu_odd : u % 2 = 1 := by
    have hev : 2 ∣ 1 + u * L := by
      rw [hm]
      exact ((dvd_pow_self _ hap.ne').mul_right d)
    have hm2 := Nat.mod_eq_zero_of_dvd hev
    rw [Nat.add_mod, Nat.mul_mod] at hm2
    by_contra hn
    have h0 : u % 2 = 0 := by omega
    simp [h0] at hm2
  have hub : u ≤ 6 := by
    by_contra! hlu
    obtain ⟨t, ht⟩ := hodd
    have htp : 0 < t := by
      by_contra! hh
      rw [show t = 0 by omega, mul_zero] at ht
      omega
    have htl : t ≤ u + 2 := Nat.le_of_dvd (by omega) ⟨d, by rwa [mul_comm t d]⟩
    have ht_odd : t % 2 = 1 := by
      by_contra hn
      have h0 : t % 2 = 0 := by omega
      have hh := congrArg (· % 2) ht
      rw [Nat.mul_mod d t, h0] at hh
      simp at hh
      omega
    have hm' : 1 + u * L = A * d := hm
    have hcalc : 1 + (u : ℤ) * L = (A : ℤ) * d := by exact_mod_cast hm'
    have htcast : (u : ℤ) + 2 = (d : ℤ) * t := by exact_mod_cast ht
    have hBcast : (B : ℤ) = 2 * (A : ℤ) := by exact_mod_cast hAB
    have he : (B : ℤ) - t = (u : ℤ) * ((L : ℤ) * t - A) := by
      linear_combination -t*hcalc + A*htcast + hBcast
    let q : ℤ := (L : ℤ) * t - A
    have huZ : 0 < (u : ℤ) := by exact_mod_cast hu
    have hlow : -(u : ℤ) < (u : ℤ) * q := by
      rw [← he]
      omega
    have hhigh : (u : ℤ) * q < 2 * (u : ℤ) := by
      rw [← he]
      omega
    have hqlo : -1 < q := by
      by_contra! hneg
      nlinarith only [hlow, mul_nonneg huZ.le (show 0 ≤ -1 - q by omega)]
    have hqhi : q < 2 := by
      by_contra! hge
      nlinarith only [hhigh, mul_nonneg huZ.le (show 0 ≤ q - 2 by omega)]
    have hqne : q ≠ 0 := by
      intro hz
      change (L : ℤ) * t - A = 0 at hz
      rw [hz, mul_zero] at he
      omega
    have hq1 : q = 1 := by omega
    change (L : ℤ) * t - A = 1 at hq1
    rw [hq1, mul_one] at he
    have hEt : B = u + t := by omega
    have hE : u + 7 = B := by
      obtain ⟨j, hj⟩ := hBdvd
      have hj1 : j = 1 := by
        by_contra hj1
        have hjne : j ≠ 0 := by rintro rfl; simp at hj
        have hle := Nat.mul_le_mul_left B (show 2 ≤ j by omega)
        omega
      simpa [hj1] using hj
    have ht7 : t = 7 := by omega
    rw [ht7] at ht
    have hmod := congrArg (· % 7) ht
    rw [Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod] at hmod
    have hm7 := pow_two_mod_seven (a + 1)
    change B % 7 = 1 ∨ B % 7 = 2 ∨ B % 7 = 4 at hm7
    omega
  have hA : A ≤ 4 := by
    by_contra! hn
    have hae : 3 ≤ a := by
      by_contra! hh
      exact (not_le_of_gt hn) (Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 2 by omega))
    have hp : 8 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) hae
    omega
  calc
    1 + u * L = A * d := hm
    _ ≤ 4 * 7 := Nat.mul_le_mul hA (by omega)
    _ = 28 := by decide

private theorem exists_large_count_with_cubic_period_obstruction (B X : ℕ) :
    ∃ n : ℕ, X ≤ n ∧ (∀ d ≤ B, ¬ 2 ∣ d → d ∣ 2*n+1) ∧
      ∀ u v L : ℕ, 0 < u → 0 < L → (u + v) % 2 = 1 →
        2 * n = 1 + u + v + u * v * L → 1 + u * L ≤ B → 1 + u * L ≤ 28 := by
  let D := (Finset.range (B + 1)).filter fun d => ¬ 2 ∣ d
  let M := ∏ d ∈ D, d
  let K : ℕ := 2 ^ (B + 3)
  have hK : 3 ≤ K := (show 3 ≤ 2 ^ 3 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hMcop : Nat.Coprime 2 M := Nat.coprime_prod_right_iff.mpr fun d hd =>
    Nat.prime_two.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hd).2
  have hMpos : 0 < M := Finset.prod_pos fun d hd =>
    Nat.pos_of_ne_zero fun he => (Finset.mem_filter.mp hd).2 (he ▸ dvd_zero 2)
  have hModd : M % 2 = 1 := by
    by_contra hn
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hMcop) (Nat.dvd_of_mod_eq_zero (by omega))
  let s := (Nat.chineseRemainder (hMcop.pow_left (B + 3)) (K - 3) (M / 2))
  let n := s.val + (K * M) * X
  have hKn : K ∣ n + 3 := by
    have hs : s.val + 3 ≡ K [MOD K] := by
      simpa only [Nat.sub_add_cancel hK] using s.property.1.add_right 3
    have hs' := Nat.modEq_zero_iff_dvd.mp (hs.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have hx : K ∣ (K*M)*X := by exact (dvd_mul_right K M).mul_right X
    have hh := Nat.dvd_add hs' hx
    simpa only [n, add_right_comm s.val 3 ((K*M)*X)] using hh
  have hMn : M ∣ 2*n + 1 := by
    have hs : 2*s.val+1 ≡ M [MOD M] := by
      simpa only [show 2*(M/2)+1 = M by omega] using
        (s.property.2.mul_left 2).add_right 1
    have hs' := Nat.modEq_zero_iff_dvd.mp (hs.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have hx : M ∣ 2*((K*M)*X) := ((dvd_mul_left M K).mul_right X).mul_left 2
    have hh := Nat.dvd_add hs' hx
    simpa only [n, Nat.mul_add, add_right_comm (2*s.val) 1 (2*((K*M)*X))] using hh
  refine ⟨n, ?_, ?_, ?_⟩
  · have hprod : 0 < K*M := Nat.mul_pos (by omega) hMpos
    have hx : X ≤ (K*M)*X := by simpa only [one_mul] using Nat.mul_le_mul_right X (show 1 ≤ K*M from hprod)
    exact hx.trans (Nat.le_add_left _ _)
  · intro d hd hodd
    exact (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hodd⟩ : d ∈ D)).trans hMn
  intro u v L hu hL hparity he hB
  let m := 1 + u * L
  let a := m.factorization 2
  let d := ordCompl[2] m
  have hmp : 0 < m := by dsimp [m]; omega
  have hm : m = 2 ^ a * d := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
  have hdm : d ∣ m := Nat.ordCompl_dvd m 2
  have hdD : d ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by have := Nat.le_of_dvd hmp hdm; omega), Nat.not_dvd_ordCompl Nat.prime_two hmp.ne'⟩
  have hdM : d ∣ M := Finset.dvd_prod_of_mem id hdD
  have he' : 2*n = 1+u+v*m := by dsimp [m]; linear_combination he
  have hodd : d ∣ u + 2 := by
    have h := Nat.dvd_sub (hdM.trans hMn) (hdm.mul_left v)
    rwa [show 2*n+1-v*m = u+2 by omega] at h
  apply cubicArm_period_le_of_shift_divisibility hu hL hm hodd
  intro ha
  have hAm : 2 ^ a ∣ m := by rw [hm]; exact dvd_mul_right _ _
  have hev : 2 ∣ m := (dvd_pow_self 2 ha.ne').trans hAm
  have hu_odd : u % 2 = 1 := by
    have hh := Nat.mod_eq_zero_of_dvd hev
    change (1 + u * L) % 2 = 0 at hh
    rw [Nat.add_mod, Nat.mul_mod] at hh
    by_contra hn
    have hz : u % 2 = 0 := by omega
    simp [hz] at hh
  have hv : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
  have h2m : (2 ^ (a+1) : ℕ) ∣ v*m := by
    rw [pow_succ']
    exact mul_dvd_mul hv hAm
  have haB : a+1 ≤ B+3 := by
    have ha' := Nat.lt_pow_self (n := a) (by decide : 1 < 2)
    have ham' := Nat.le_of_dvd hmp hAm
    omega
  have h2K : (2 ^ (a+1) : ℕ) ∣ K := pow_dvd_pow 2 haB
  have h2n : (2 ^ (a+1) : ℕ) ∣ 2*(n+3) := (h2K.trans hKn).mul_left 2
  have h := Nat.dvd_sub h2n h2m
  rwa [show 2*(n+3)-v*m = u+7 by omega] at h

/-- For any cutoff, arbitrarily large counts avoid all cubic progressions whose
period parameter lies strictly between 28 and the cutoff. -/
theorem exists_large_count_avoiding_cubic_periods (B X : ℕ) :
    ∃ n : ℕ, X ≤ n ∧ ∀ u v L : ℕ, 0 < u → 0 < L → (u + v) % 2 = 1 →
      2 * n = 1 + u + v + u * v * L → 1 + u * L ≤ B → 1 + u * L ≤ 28 := by
  obtain ⟨n, hn, _, hperiod⟩ := exists_large_count_with_cubic_period_obstruction B X
  exact ⟨n, hn, hperiod⟩

open Filter in
/-- Even on a sequence avoiding all these cubic progressions in successively larger
ranges, the full diagram multiplicities tend to infinity. -/
theorem exists_growing_fibers_avoiding_cubic_periods :
    ∃ f : ℕ → ℕ,
      Tendsto (fun B => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f B}) atTop atTop ∧
      ∀ B u v L : ℕ, 0 < u → 0 < L → (u + v) % 2 = 1 →
        2 * f B = 1 + u + v + u * v * L → 1 + u * L ≤ B → 1 + u * L ≤ 28 := by
  choose f hf using fun B => exists_large_count_with_cubic_period_obstruction B B
  refine ⟨f, ?_, fun B => (hf B).2.2⟩
  apply tendsto_fiber_of_eventual_tail_matches (infinite_negative_half_residue_matches 1 (by decide))
  · refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop k] with B hB
    exact hB.trans (hf B).1
  · rintro μ ⟨hc, hm⟩
    filter_upwards [eventually_ge_atTop (subdiagramCount μ)] with B hB
    apply tailMatches_of_scaled_modEq hc hm
    apply Int.modEq_iff_dvd.mpr
    have h := (hf B).2.1 _ hB (Nat.prime_two.coprime_iff_not_dvd.mp hc.symm)
    have hZ : (subdiagramCount μ : ℤ) ∣ 2 * (f B : ℤ) + 1 := by exact_mod_cast h
    change (subdiagramCount μ : ℤ) ∣ -(1 : ℤ) - 2 * (f B : ℤ)
    rw [show -(1 : ℤ) - 2 * (f B : ℤ) = -(2 * (f B : ℤ) + 1) by ring]
    exact dvd_neg.mpr hZ

end CubicPeriodObstruction

section DurfeeDecomposition

private theorem exists_missing_diagonal_cell (μ : YoungDiagram) : ∃ k, (k,k) ∉ μ := by
  refine ⟨μ.rowLen 0, ?_⟩
  intro h
  exact (lt_irrefl _) ((YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le
    (μ.rowLen_anti 0 _ (Nat.zero_le _)))

/-- The side length of the largest square contained in a Young diagram. -/
noncomputable def durfeeRank (μ : YoungDiagram) : ℕ := Nat.find (exists_missing_diagonal_cell μ)

theorem mem_diag_iff_lt_durfeeRank (μ : YoungDiagram) (k : ℕ) :
    (k,k) ∈ μ ↔ k < durfeeRank μ := by
  constructor
  · intro h
    by_contra! hk
    exact (Nat.find_spec (exists_missing_diagonal_cell μ)) (μ.up_left_mem hk hk h)
  · intro hk
    by_contra hn
    exact (not_le_of_gt hk) (Nat.find_min' (exists_missing_diagonal_cell μ) hn)

theorem durfeeRank_mono {μ ν : YoungDiagram} (h : μ ≤ ν) : durfeeRank μ ≤ durfeeRank ν := by
  by_contra! hl
  have hc := (mem_diag_iff_lt_durfeeRank μ _).mpr hl
  exact (lt_irrefl _) ((mem_diag_iff_lt_durfeeRank ν _).mp (h hc))

private def shiftColumn (k : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (p.1, p.2 + k)
  inj' := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    change (i, j + k) = (u, v + k) at h
    obtain ⟨hrow, hcol⟩ := Prod.mk.inj h
    exact Prod.ext hrow (Nat.add_right_cancel hcol)

private theorem shiftColumn_apply (k i j : ℕ) : shiftColumn k (i,j) = (i,j+k) := rfl

/-- The portion to the right of the first `k` columns, in the first `k` rows. -/
noncomputable def durfeeArm (μ : YoungDiagram) (k : ℕ) : YoungDiagram where
  cells := (μ.cells.preimage (shiftColumn k) (shiftColumn k).injective.injOn).filter
    (fun p => p.1 < k)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨u,v⟩ hl h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_preimage, shiftColumn_apply,
      YoungDiagram.mem_cells] at h ⊢
    exact ⟨μ.up_left_mem hl.1 (Nat.add_le_add_right hl.2 k) h.1, hl.1.trans_lt h.2⟩

@[simp] theorem mem_durfeeArm {μ : YoungDiagram} {k i j : ℕ} :
    (i,j) ∈ durfeeArm μ k ↔ (i,j+k) ∈ μ ∧ i < k := by
  change (i,j) ∈ (μ.cells.preimage (shiftColumn k) (shiftColumn k).injective.injOn).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_preimage, shiftColumn_apply, YoungDiagram.mem_cells]

private theorem durfeeArm_mono {μ ν : YoungDiagram} (h : μ ≤ ν) (k : ℕ) :
    durfeeArm μ k ≤ durfeeArm ν k := by
  rintro ⟨i,j⟩ hp
  exact mem_durfeeArm.mpr ⟨h (mem_durfeeArm.mp hp).1, (mem_durfeeArm.mp hp).2⟩

private def insideDurfeeArms (k : ℕ) (A B : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  (p.1 < k ∧ p.2 < k) ∨
    (p.1 < k ∧ k ≤ p.2 ∧ (p.1,p.2-k) ∈ A) ∨
    (p.2 < k ∧ k ≤ p.1 ∧ (p.2,p.1-k) ∈ B)

private theorem insideDurfeeArms_isLowerSet (k : ℕ) (A B : YoungDiagram) :
    IsLowerSet {p | insideDurfeeArms k A B p} := by
  rintro ⟨i,j⟩ ⟨u,v⟩ hle h
  have hu : u ≤ i := hle.1
  have hv : v ≤ j := hle.2
  rcases h with ⟨hi,hj⟩ | ⟨hi,_,hA⟩ | ⟨hj,_,hB⟩
  · exact Or.inl ⟨hu.trans_lt hi, hv.trans_lt hj⟩
  · by_cases hk : v < k
    · exact Or.inl ⟨hu.trans_lt hi, hk⟩
    · exact Or.inr (Or.inl ⟨hu.trans_lt hi, Nat.le_of_not_gt hk,
        A.up_left_mem hu (Nat.sub_le_sub_right hv k) hA⟩)
  · by_cases hk : u < k
    · exact Or.inl ⟨hk, hv.trans_lt hj⟩
    · exact Or.inr (Or.inr ⟨hv.trans_lt hj, Nat.le_of_not_gt hk,
        B.up_left_mem hv (Nat.sub_le_sub_right hu k) hB⟩)

private noncomputable def assembleDurfee (μ : YoungDiagram) (k : ℕ) (A B : YoungDiagram) :
    YoungDiagram := by
  classical
  exact ⟨μ.cells.filter (insideDurfeeArms k A B), by
    intro p q hle hp
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hp ⊢
    exact ⟨μ.isLowerSet hle hp.1, insideDurfeeArms_isLowerSet k A B hle hp.2⟩⟩

private theorem mem_assembleDurfee {μ A B : YoungDiagram} {k i j : ℕ} :
    (i,j) ∈ assembleDurfee μ k A B ↔ (i,j) ∈ μ ∧ insideDurfeeArms k A B (i,j) := by
  classical
  change (i,j) ∈ μ.cells.filter (insideDurfeeArms k A B) ↔ _
  rw [Finset.mem_filter, YoungDiagram.mem_cells]

private theorem assembleDurfee_le (μ : YoungDiagram) (k : ℕ) (A B : YoungDiagram) :
    assembleDurfee μ k A B ≤ μ := by
  rintro ⟨i,j⟩ h
  exact (mem_assembleDurfee.mp h).1

private theorem durfeeRank_assembleDurfee {μ A B : YoungDiagram} {k : ℕ}
    (hk : k ≤ durfeeRank μ) : durfeeRank (assembleDurfee μ k A B) = k := by
  have hupper : durfeeRank (assembleDurfee μ k A B) ≤ k := by
    by_contra! hlt
    have hp := (mem_diag_iff_lt_durfeeRank (assembleDurfee μ k A B) k).mpr hlt
    simpa [insideDurfeeArms] using (mem_assembleDurfee.mp hp).2
  apply le_antisymm hupper
  by_contra! hlt
  let t := durfeeRank (assembleDurfee μ k A B)
  have ht : t < k := hlt
  have hp : (t,t) ∈ μ := (mem_diag_iff_lt_durfeeRank μ t).mpr (ht.trans_le hk)
  exact (lt_irrefl t) ((mem_diag_iff_lt_durfeeRank _ t).mp
    (mem_assembleDurfee.mpr ⟨hp, Or.inl ⟨ht,ht⟩⟩))

private theorem durfeeArm_assembleDurfee {μ A B : YoungDiagram} {k : ℕ} (hA : A ≤ durfeeArm μ k) :
    durfeeArm (assembleDurfee μ k A B) k = A := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_durfeeArm, mem_assembleDurfee, insideDurfeeArms,
    Nat.not_lt.mpr (Nat.le_add_left k j), and_false, false_and, false_or, or_false,
    Nat.le_add_left k j, true_and, Nat.add_sub_cancel]
  constructor
  · exact fun h => h.1.2.2
  · intro h
    obtain ⟨hμ, hi⟩ := mem_durfeeArm.mp (hA h)
    exact ⟨⟨hμ, hi, h⟩, hi⟩

private theorem assembleDurfee_transpose (μ : YoungDiagram) (k : ℕ) (A B : YoungDiagram) :
    (assembleDurfee μ k A B).transpose = assembleDurfee μ.transpose k B A := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_assembleDurfee, mem_assembleDurfee,
    YoungDiagram.mem_transpose, Prod.swap_prod_mk]
  unfold insideDurfeeArms
  tauto

private theorem transpose_le_transpose {ν μ : YoungDiagram} (h : ν ≤ μ) : ν.transpose ≤ μ.transpose := by
  rintro ⟨i,j⟩ hp
  exact YoungDiagram.mem_transpose.mpr (h (YoungDiagram.mem_transpose.mp hp))

private theorem assembleDurfee_of_rank {ν μ : YoungDiagram} {k : ℕ} (hν : ν ≤ μ)
    (hk : durfeeRank ν = k) : assembleDurfee μ k (durfeeArm ν k) (durfeeArm ν.transpose k) = ν := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_assembleDurfee]
  constructor
  · rintro ⟨_, h⟩
    rcases h with ⟨hi,hj⟩ | ⟨hi,hj,hA⟩ | ⟨hj,hi,hB⟩
    · have hm : (max i j,max i j) ∈ ν := (mem_diag_iff_lt_durfeeRank ν _).mpr
        (hk ▸ max_lt hi hj)
      exact ν.up_left_mem (le_max_left _ _) (le_max_right _ _) hm
    · have he := (mem_durfeeArm.mp hA).1
      rwa [Nat.sub_add_cancel hj] at he
    · have he := YoungDiagram.mem_transpose.mp (mem_durfeeArm.mp hB).1
      rwa [Prod.swap_prod_mk, Nat.sub_add_cancel hi] at he
  · intro h
    refine ⟨hν h, ?_⟩
    by_cases hi : i < k <;> by_cases hj : j < k
    · exact Or.inl ⟨hi,hj⟩
    · have hle := Nat.le_of_not_gt hj
      exact Or.inr (Or.inl ⟨hi, hle, mem_durfeeArm.mpr ⟨by rwa [Nat.sub_add_cancel hle], hi⟩⟩)
    · have hle := Nat.le_of_not_gt hi
      exact Or.inr (Or.inr ⟨hj, hle, mem_durfeeArm.mpr
        ⟨by rwa [Nat.sub_add_cancel hle, YoungDiagram.mem_transpose, Prod.swap_prod_mk], hj⟩⟩)
    · have hcell := ν.up_left_mem (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj) h
      have hl := (mem_diag_iff_lt_durfeeRank ν k).mp hcell
      omega

/-- Subdiagrams of Durfee rank `k` are in bijection with independent choices of
subdiagrams of the right and lower arms outside the square. -/
noncomputable def durfeeSliceEquiv (μ : YoungDiagram) (k : ℕ) (hk : k ≤ durfeeRank μ) :
    {ν : YoungDiagram // ν ≤ μ ∧ durfeeRank ν = k} ≃
      Set.Iic (durfeeArm μ k) × Set.Iic (durfeeArm μ.transpose k) where
  toFun ν := ⟨⟨durfeeArm ν.val k, durfeeArm_mono ν.property.1 k⟩,
    ⟨durfeeArm ν.val.transpose k, durfeeArm_mono (transpose_le_transpose ν.property.1) k⟩⟩
  invFun arms := ⟨assembleDurfee μ k arms.1.val arms.2.val,
    assembleDurfee_le μ k _ _, durfeeRank_assembleDurfee hk⟩
  left_inv ν := Subtype.ext (assembleDurfee_of_rank ν.property.1 ν.property.2)
  right_inv arms := by
    apply Prod.ext <;> apply Subtype.ext
    · exact durfeeArm_assembleDurfee arms.1.property
    · change durfeeArm (assembleDurfee μ k arms.1.val arms.2.val).transpose k = arms.2.val
      rw [assembleDurfee_transpose, durfeeArm_assembleDurfee arms.2.property]

/-- The number of subdiagrams in one Durfee slice factors into its two arm counts. -/
theorem subdiagramCount_durfeeSlice (μ : YoungDiagram) (k : ℕ) (hk : k ≤ durfeeRank μ) :
    Set.ncard {ν : YoungDiagram | ν ≤ μ ∧ durfeeRank ν = k} =
      subdiagramCount (durfeeArm μ k) * subdiagramCount (durfeeArm μ.transpose k) := by
  let S : Set YoungDiagram := {ν | ν ≤ μ ∧ durfeeRank ν = k}
  have h : Nat.card S = _ := Nat.card_congr (durfeeSliceEquiv μ k hk)
  simpa only [Nat.card_prod, Nat.card_coe_set_eq, S, subdiagramCount] using h

/-- Sum of the products of the two arm counts over all possible Durfee ranks. -/
theorem subdiagramCount_eq_sum_durfee (μ : YoungDiagram) :
    subdiagramCount μ = ∑ k ∈ Finset.range (durfeeRank μ + 1),
      subdiagramCount (durfeeArm μ k) * subdiagramCount (durfeeArm μ.transpose k) := by
  classical
  rw [← card_subdiagramFinset, Finset.card_eq_sum_card_fiberwise
    (f := durfeeRank) (t := Finset.range (durfeeRank μ + 1)) (by
      intro ν hν
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (durfeeRank_mono (mem_subdiagramFinset.mp hν))))]
  apply Finset.sum_congr rfl
  intro k hk
  have he : ((subdiagramFinset μ).filter (fun ν => durfeeRank ν = k) : Set YoungDiagram) =
      {ν | ν ≤ μ ∧ durfeeRank ν = k} := by
    ext ν
    simp
  rw [← Set.ncard_coe_finset, he]
  exact subdiagramCount_durfeeSlice μ k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private theorem rowLen_zero_eq_durfeeArm_add_rank {ν : YoungDiagram} {k : ℕ}
    (hk : durfeeRank ν = k) : ν.rowLen 0 = k + (durfeeArm ν k).rowLen 0 := by
  cases k with
  | zero =>
    have hν : ν.rowLen 0 = 0 := by
      by_contra! hn
      have hc : (0,0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
      have hr := (mem_diag_iff_lt_durfeeRank ν 0).mp hc
      omega
    have hA : (durfeeArm ν 0).rowLen 0 = 0 := by
      by_contra! hn
      have hc : (0,0) ∈ durfeeArm ν 0 := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
      exact (lt_irrefl 0) (mem_durfeeArm.mp hc).2
    simp [hν, hA]
  | succ k =>
    have hν : k + 1 ≤ ν.rowLen 0 := by
      have hc : (k,k) ∈ ν := (mem_diag_iff_lt_durfeeRank ν k).mpr (by omega)
      exact YoungDiagram.mem_iff_lt_rowLen.mp (ν.up_left_mem (Nat.zero_le k) le_rfl hc)
    have hA : (durfeeArm ν (k + 1)).rowLen 0 = ν.rowLen 0 - (k + 1) := by
      apply eq_of_lt_iff_lt
      intro j
      rw [← YoungDiagram.mem_iff_lt_rowLen, mem_durfeeArm, YoungDiagram.mem_iff_lt_rowLen,
        and_iff_left (Nat.zero_lt_succ k)]
      omega
    rw [hA]
    omega

private theorem sum_rowLen_durfeeSlice (μ : YoungDiagram) (k : ℕ) (hk : k ≤ durfeeRank μ) :
    ∑ ν ∈ (subdiagramFinset μ).filter (fun ν => durfeeRank ν = k), ν.rowLen 0 =
      (k * subdiagramCount (durfeeArm μ k) + firstRowSum (durfeeArm μ k)) *
        subdiagramCount (durfeeArm μ.transpose k) := by
  classical
  let F := (subdiagramFinset μ).filter (fun ν => durfeeRank ν = k)
  let A := subdiagramFinset (durfeeArm μ k)
  let B := subdiagramFinset (durfeeArm μ.transpose k)
  let arms (ν : YoungDiagram) := (durfeeArm ν k, durfeeArm ν.transpose k)
  let assemble (p : YoungDiagram × YoungDiagram) := assembleDurfee μ k p.1 p.2
  have hA (ν) (hν : ν ∈ F) : arms ν ∈ A ×ˢ B := by
    have hle := mem_subdiagramFinset.mp (Finset.mem_filter.mp hν).1
    exact Finset.mem_product.mpr ⟨mem_subdiagramFinset.mpr (durfeeArm_mono hle k),
      mem_subdiagramFinset.mpr (durfeeArm_mono (transpose_le_transpose hle) k)⟩
  have hF (p) (_ : p ∈ A ×ˢ B) : assemble p ∈ F :=
    Finset.mem_filter.mpr ⟨mem_subdiagramFinset.mpr (assembleDurfee_le μ k _ _), durfeeRank_assembleDurfee hk⟩
  calc
    _ = ∑ p ∈ A ×ˢ B, (k + p.1.rowLen 0) := by
      apply Finset.sum_nbij' arms assemble hA hF
      · intro ν hν
        obtain ⟨hle, hνr⟩ := Finset.mem_filter.mp hν
        exact assembleDurfee_of_rank (mem_subdiagramFinset.mp hle) hνr
      · intro p hp
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
        apply Prod.ext
        · exact durfeeArm_assembleDurfee (mem_subdiagramFinset.mp ha)
        · change durfeeArm (assembleDurfee μ k p.1 p.2).transpose k = p.2
          rw [assembleDurfee_transpose, durfeeArm_assembleDurfee (mem_subdiagramFinset.mp hb)]
      · intro ν hν
        exact rowLen_zero_eq_durfeeArm_add_rank (Finset.mem_filter.mp hν).2
    _ = _ := by
      rw [Finset.sum_product, ← card_subdiagramFinset, ← card_subdiagramFinset (durfeeArm μ.transpose k)]
      rw [firstRowSum]
      change (∑ a ∈ A, ∑ _ ∈ B, (k+a.rowLen 0)) = (k*A.card + ∑ a ∈ A, a.rowLen 0) * B.card
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum, Finset.sum_add_distrib]
      ring

/-- The first-row sum decomposes by Durfee rank and separates the two arms. -/
theorem firstRowSum_eq_sum_durfee (μ : YoungDiagram) :
    firstRowSum μ = ∑ k ∈ Finset.range (durfeeRank μ + 1),
      (k * subdiagramCount (durfeeArm μ k) + firstRowSum (durfeeArm μ k)) *
        subdiagramCount (durfeeArm μ.transpose k) := by
  classical
  conv_lhs => rw [firstRowSum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := durfeeRank) (t := Finset.range (durfeeRank μ + 1)) (by
    intro ν hν
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (durfeeRank_mono (mem_subdiagramFinset.mp hν))))]
  exact Finset.sum_congr rfl fun k hk => sum_rowLen_durfeeSlice μ k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

end DurfeeDecomposition

section RankTwoTailObstruction

private theorem mem_oneColumn_iff {h i j : ℕ} : (i,j) ∈ oneColumn h ↔ i < h ∧ j = 0 := by
  rw [oneColumn, YoungDiagram.mem_transpose, Prod.swap_prod_mk]
  cases j with
  | zero => simp [fromRows]
  | succ j => simp [fromRows]

private theorem capWidth_one_eq_oneColumn (σ : YoungDiagram) :
    capWidth 1 σ = oneColumn (σ.colLen 0) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_capWidth, mem_oneColumn_iff]
  by_cases hj : j = 0
  · subst j
    simp [YoungDiagram.mem_iff_lt_colLen]
  · have hn : ¬ j < 1 := by omega
    simp [hj, hn]

private theorem width_two_count_decomposition (σ : YoungDiagram) :
    ∃ T : ℕ, subdiagramCount σ = σ.colLen 0 + 1 + T ∧
      (T = 0 ∨ σ.colLen 0 ≤ T) := by
  let H := σ.colLen 0
  have hcap : subdiagramCount (capWidth 1 σ) = H + 1 := by
    rw [capWidth_one_eq_oneColumn, oneColumn_count]
  have hle : H + 1 ≤ subdiagramCount σ := by
    rw [← hcap]
    exact Set.ncard_le_ncard (fun _ h => (le_capWidth_iff.mp h).1) (subdiagrams_finite _)
  refine ⟨subdiagramCount σ - (H + 1), by omega, ?_⟩
  by_cases hσ : σ.rowLen 0 ≤ 1
  · left
    rw [capWidth_eq_self hσ] at hcap
    omega
  · right
    have hw : 2 ≤ σ.rowLen 0 := by omega
    have hc : (0,0) ∈ σ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hH : 0 < H := YoungDiagram.mem_iff_lt_colLen.mp hc
    let ν := hookDiagram 2 (H - 1) (by decide)
    have hν : ν ≤ σ := by
      rintro ⟨i,j⟩ hp
      cases i with
      | zero =>
        exact YoungDiagram.mem_iff_lt_rowLen.mpr ((mem_prependRow_zero.mp hp).trans_le hw)
      | succ i =>
        obtain ⟨hi, rfl⟩ := mem_oneColumn_iff.mp (mem_prependRow_succ.mp hp)
        exact YoungDiagram.mem_iff_lt_colLen.mpr (by change i + 1 < H; omega)
    have hmono : subdiagramCount ν ≤ subdiagramCount σ :=
      Set.ncard_le_ncard (fun _ h => h.trans hν) (subdiagrams_finite _)
    have hcν : subdiagramCount ν = 1 + 2 * H := by
      dsimp only [ν]
      rw [(hookDiagram_moments 2 (H - 1) (by decide)).1, Nat.sub_add_cancel hH]
    omega

private theorem prependRow_width_two_moments (σ : YoungDiagram) {a : ℕ}
    (hw : σ.rowLen 0 ≤ a) (h2 : σ.rowLen 0 ≤ 2) (ha : 0 < a) :
    let ν := prependRow a σ hw
    subdiagramCount ν = (a - 1) * subdiagramCount σ + (σ.colLen 0 + 2) ∧
    (a + 2) * subdiagramCount ν = 2 * firstRowSum ν + a * (σ.colLen 0 + 2) + 2 := by
  let H := σ.colLen 0
  let C := subdiagramCount σ
  have hcap0 : subdiagramCount (capWidth 0 σ) = 1 := by
    have he : capWidth 0 σ = ⊥ := by
      apply SetLike.ext
      rintro ⟨i,j⟩
      simp
    rw [he, subdiagramCount_bot]
  have hcap1 : subdiagramCount (capWidth 1 σ) = H + 1 := by
    rw [capWidth_one_eq_oneColumn, oneColumn_count]
  have hcap (k : ℕ) (hk : 2 ≤ k) : subdiagramCount (capWidth k σ) = C := by
    rw [capWidth_eq_self (h2.trans hk)]
  have hsum : (∑ k ∈ Finset.range (a + 1), subdiagramCount (capWidth k σ)) + C = a*C + (H+2) ∧
      2*(∑ k ∈ Finset.range (a + 1), k * subdiagramCount (capWidth k σ)) + 2*C =
        a*(a+1)*C + 2*(H+1) := by
    clear hw
    induction a, ha using Nat.le_induction with
    | base => simp [Finset.sum_range_succ, hcap0, hcap1]; omega
    | succ a ha ih =>
      obtain ⟨hc, hs⟩ := ih
      have hC := hcap (a + 1) (by omega)
      constructor
      · rw [show a.succ + 1 = (a + 1) + 1 by omega, Finset.sum_range_succ, hC]
        nlinarith only [hc]
      · rw [show a.succ + 1 = (a + 1) + 1 by omega, Finset.sum_range_succ, hC]
        nlinarith only [hs]
  rw [← subdiagramCount_prependRow_sum σ hw, ← firstRowSum_prependRow σ hw] at hsum
  obtain ⟨hC, hS⟩ := hsum
  dsimp only
  constructor
  · change subdiagramCount (prependRow a σ hw) = (a - 1) * C + (H + 2)
    have hh : a * C = (a - 1) * C + C := by
      nth_rw 1 [← Nat.sub_add_cancel ha]
      ring
    omega
  · nlinarith only [congrArg ((a+2)*·) hC, hS]

private theorem count_bound_of_negative_width_two_tail {a H T M r : ℕ}
    (hr : 0 < r) (ha : 0 < a) (hT : T = 0 ∨ H ≤ T)
    (hM : M = (a - 1) * (H + 1 + T) + (H + 2)) (hd : M ∣ a * (H + 2) + (2 * r + 2)) :
    M ≤ (2*r+2)*(4*r+7)+(2*r+5) := by
  have hb : 2*r+5 ≤ (2*r+2)*(4*r+7)+(2*r+5) := Nat.le_add_left _ _
  have hc : 4*r+1 ≤ (2*r+2)*(4*r+7)+(2*r+5) := by
    have hp : 4*r+7 ≤ (2*r+2)*(4*r+7) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (4*r+7) (show 1 ≤ 2*r+2 by omega)
    omega
  by_cases h1 : a = 1
  · simp [h1] at hM hd
    have hc : M ∣ M + (2*r+2) := by rwa [← hM] at hd
    have hh : M ∣ 2*r+2 := by simpa using Nat.dvd_sub hc (dvd_refl M)
    exact (Nat.le_of_dvd (by omega) hh).trans (by omega)
  have ha2 : 2 ≤ a := by omega
  have he : (a - 1) + 1 = a := Nat.sub_add_cancel ha
  have hm : M = a * H + a + 1 + (a - 1) * T := by
    rw [hM]
    rw [← he] at ⊢
    have hs : ((a-1)+1)-1 = a-1 := Nat.add_sub_cancel _ _
    rw [hs]
    ring
  by_cases hz : T = 0
  · rw [hz, mul_zero, add_zero] at hm
    have hd' : M ∣ a + 2*r + 1 := by
      have hh : a * (H + 2) + (2*r+2) - M = a + 2*r + 1 := by rw [Nat.mul_add]; omega
      simpa only [hh] using Nat.dvd_sub hd (dvd_refl M)
    by_cases hzero : H = 0
    · have hsmall : M ∣ 2*r := by
        have hh : a + 2*r + 1 - M = 2*r := by rw [hzero, mul_zero, zero_add] at hm; omega
        simpa only [hh] using Nat.dvd_sub hd' (dvd_refl M)
      exact (Nat.le_of_dvd (by omega) hsmall).trans (by omega)
    · have hle := Nat.le_of_dvd (by omega) hd'
      have hmul : a ≤ a * H := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hzero)
      omega
  by_cases ht1 : T = 1
  · have hh : a * (H + 2) + (2*r+2) - M = 2*r+2 := by
      rw [ht1, mul_one] at hm
      rw [Nat.mul_add]
      omega
    have hs : M ∣ 2*r+2 := by simpa only [hh] using Nat.dvd_sub hd (dvd_refl M)
    exact (Nat.le_of_dvd (by omega) hs).trans (by omega)
  have hT2 : 2 ≤ T := by omega
  have hub := hT.resolve_left hz
  have hle : M ≤ a * (H + 2) + (2*r+2) := Nat.le_of_dvd (by positivity) hd
  have hmult : (a - 1) * T ≤ a + 2*r + 1 := by rw [Nat.mul_add] at hle; omega
  have hab : a ≤ 2*r+3 := by
    have hp := Nat.mul_le_mul_left (a-1) hT2
    rw [mul_comm (a - 1) 2] at hp
    omega
  have htb : T ≤ 2*r+3 := by
    have har : (a-1) + (2*r+2) ≤ (a-1) * (2*r+3) := by
      have hm := Nat.mul_le_mul_right (2*r+2) (show 1 ≤ a-1 by omega)
      rw [show 2*r+3 = (2*r+2)+1 by omega, Nat.mul_add, mul_one]
      simpa only [one_mul, add_comm] using Nat.add_le_add_right hm (a-1)
    exact le_of_mul_le_mul_left (by omega : (a-1)*T ≤ (a-1)*(2*r+3))
      (by omega : 0 < a-1)
  rw [hM]
  exact Nat.add_le_add (Nat.mul_le_mul (by omega : a - 1 ≤ 2*r+2) (by omega : H + 1 + T ≤ 4*r+7))
    (by omega : H + 2 ≤ 2*r+5)

/-- A tail whose second row has width at most two and which matches `-r`,
for positive `r`, has a period bounded in terms of `r`. -/
theorem subdiagramCount_le_of_negative_width_two_tail {μ : YoungDiagram} {r : ℕ} (hr : 0 < r)
    (hwidth : (dropFirstRow μ).rowLen 0 ≤ 2) (hneg : subdiagramCount μ ∣ tailBase μ + r) :
    subdiagramCount μ ≤ (2*r+2)*(4*r+7)+(2*r+5) := by
  let a := μ.rowLen 0
  let σ := dropFirstRow μ
  let M := subdiagramCount μ
  let H := σ.colLen 0
  by_cases ha : a = 0
  · have hm : μ = ⊥ := by
      apply bot_unique
      rintro ⟨i,j⟩ h
      have hc := YoungDiagram.mem_iff_lt_rowLen.mp h
      have hh := μ.rowLen_anti 0 i (Nat.zero_le _)
      change μ.rowLen 0 = 0 at ha
      omega
    rw [hm, subdiagramCount_bot]
    change 0 < (2*r+2)*(4*r+7)+(2*r+5)
    positivity
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  have hfit : σ.rowLen 0 ≤ a := dropFirstRow_width_le μ
  obtain ⟨T, hT, hbound⟩ := width_two_count_decomposition σ
  have hT : subdiagramCount σ = H + 1 + T := hT
  have hbound : T = 0 ∨ H ≤ T := hbound
  have hμ : prependRow a σ hfit = μ := prepend_dropFirstRow rfl hfit
  have hdata := prependRow_width_two_moments σ hfit hwidth ha'
  dsimp only at hdata
  rw [hμ] at hdata
  have hphase : M ∣ a * (H + 2) + (2*r+2) := by
    have hc := subdiagramCount_prependRow_add_firstRowSum μ (tailWidth_le μ)
    change tailBase μ + firstRowSum μ = _ at hc
    have hs : M ∣ tailBase μ + firstRowSum μ := hc ▸ dvd_mul_left _ _
    have hn : (M : ℤ) ∣ (firstRowSum μ : ℤ) - r := by
      have hz : (M : ℤ) ∣ (tailBase μ : ℤ) + (firstRowSum μ : ℤ) := by exact_mod_cast hs
      have hh : (M : ℤ) ∣ (tailBase μ : ℤ) + r := by exact_mod_cast hneg
      have hid : (tailBase μ : ℤ) + (firstRowSum μ : ℤ) - ((tailBase μ : ℤ) + r) =
          (firstRowSum μ : ℤ) - r := by ring
      simpa only [hid] using hz.sub hh
    have he : (a + 2) * (M : ℤ) = 2 * (firstRowSum μ : ℤ) + a * ((H : ℤ) + 2) + 2 := by
      exact_mod_cast hdata.2
    have hd : (M : ℤ) ∣ (a : ℤ) * ((H : ℤ) + 2) + (2*r+2) := by
      have hh := (show (M : ℤ) ∣ ((a : ℤ) + 2) * M from dvd_mul_left _ _).sub (hn.mul_left 2)
      have hid : ((a : ℤ) + 2) * M - 2 * ((firstRowSum μ : ℤ) - r) =
          (a : ℤ) * ((H : ℤ) + 2) + (2*r+2) := by linarith only [he]
      rwa [hid] at hh
    exact_mod_cast hd
  apply count_bound_of_negative_width_two_tail hr ha' hbound _ hphase
  rw [← hT]
  exact hdata.1

/-- Every strictly negative integer matches only finitely many tails whose second
row has width at most two. -/
theorem finite_negative_width_two_tails (r : ℕ) (hr : 0 < r) :
    {μ : YoungDiagram | (dropFirstRow μ).rowLen 0 ≤ 2 ∧ subdiagramCount μ ∣ tailBase μ + r}.Finite := by
  let bound := (2*r+2)*(4*r+7)+(2*r+5)
  apply ((Finset.range (bound + 1)).finite_toSet.biUnion
    (fun k _ => subdiagramCount_fiber_finite k)).subset
  rintro μ ⟨hμ, hneg⟩
  exact Set.mem_iUnion₂.mpr ⟨subdiagramCount μ, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (subdiagramCount_le_of_negative_width_two_tail hr hμ hneg)), rfl⟩

/-- Prepending a row creates a diagram of Durfee rank at most two exactly when
its tail's second row has width at most two. -/
theorem durfeeRank_prependRow_le_two_iff (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    durfeeRank (prependRow w μ hw) ≤ 2 ↔ (dropFirstRow μ).rowLen 0 ≤ 2 := by
  rw [← not_lt, ← mem_diag_iff_lt_durfeeRank, ← not_lt, ← YoungDiagram.mem_iff_lt_rowLen,
    mem_dropFirstRow, mem_prependRow_succ]

/-- Fixed tails that only construct diagrams of Durfee rank at most two cannot
produce arbitrarily high uniform coverage. -/
theorem rank_two_tail_cover_obstruction :
    ∃ k : ℕ, ∀ (tails : Finset YoungDiagram), (∀ μ ∈ tails, (dropFirstRow μ).rowLen 0 ≤ 2) →
      ∀ N : ℕ, ∃ n ≥ N, Set.ncard {μ | μ ∈ tails ∧ tailMatches μ n} ≤ k := by
  let S : Set YoungDiagram := {μ | (dropFirstRow μ).rowLen 0 ≤ 2 ∧ subdiagramCount μ ∣ tailBase μ + 1}
  refine ⟨S.ncard, fun tails ht N => ?_⟩
  let M := ∏ μ ∈ tails, subdiagramCount μ
  have hM : 0 < M := Finset.prod_pos fun μ _ => count_pos μ
  let n := (N + 1) * M - 1
  have hle : N + 1 ≤ (N + 1) * M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 1) hM
  refine ⟨n, by dsimp [n]; omega, Set.ncard_le_ncard ?_ (finite_negative_width_two_tails 1 (by decide))⟩
  rintro μ ⟨hμ, hm⟩
  have hd : subdiagramCount μ ∣ n + 1 := by
    have he : subdiagramCount μ ∣ M := Finset.dvd_prod_of_mem subdiagramCount hμ
    have hn : n + 1 = (N + 1) * M := by dsimp [n]; omega
    rw [hn]
    exact he.mul_left _
  exact ⟨ht μ hμ, Nat.modEq_zero_iff_dvd.mp
    ((hm.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩

end RankTwoTailObstruction

section RankTwoFactorization

private theorem durfeeArm_zero (μ : YoungDiagram) : durfeeArm μ 0 = ⊥ := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp

private theorem durfeeArm_one (μ : YoungDiagram) :
    durfeeArm μ 1 = fromRows [μ.rowLen 0 - 1] := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  cases i with
  | zero =>
    rw [mem_durfeeArm, YoungDiagram.mem_iff_lt_rowLen]
    simp only [fromRows, mem_prependRow_zero]
    omega
  | succ i => simp [fromRows]

private theorem durfeeArm_two (μ : YoungDiagram) :
    durfeeArm μ 2 = fromRows [μ.rowLen 0 - 2, μ.rowLen 1 - 2] := by
  have hw : (fromRows [μ.rowLen 1 - 2]).rowLen 0 ≤ μ.rowLen 0 - 2 := by
    simpa only [rowLen_fromRows_cons] using Nat.sub_le_sub_right (μ.rowLen_anti 0 1 (by decide)) 2
  rw [fromRows_prependRow _ _ hw]
  apply SetLike.ext
  rintro ⟨i,j⟩
  cases i with
  | zero =>
    rw [mem_durfeeArm, YoungDiagram.mem_iff_lt_rowLen, mem_prependRow_zero]
    omega
  | succ i =>
    rw [mem_prependRow_succ]
    cases i with
    | zero =>
      rw [mem_durfeeArm, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
        rowLen_fromRows_cons]
      change (j + 2 < μ.rowLen 1 ∧ 1 < 2) ↔ j < μ.rowLen 1 - 2
      omega
    | succ i => simp [fromRows]

private theorem durfeeArm_one_count (μ : YoungDiagram) (h : 0 < μ.rowLen 0) :
    subdiagramCount (durfeeArm μ 1) = μ.rowLen 0 := by
  rw [durfeeArm_one, count_single_row, Nat.sub_add_cancel h]

private theorem durfeeArm_two_count (μ : YoungDiagram) (h : 2 ≤ μ.rowLen 1) :
    2 * subdiagramCount (durfeeArm μ 2) = (μ.rowLen 1 - 1) * (2 * μ.rowLen 0 - μ.rowLen 1) := by
  have hw := μ.rowLen_anti 0 1 (by decide)
  rw [durfeeArm_two, show μ.rowLen 0 - 2 = (μ.rowLen 1 - 2) + (μ.rowLen 0 - μ.rowLen 1) by omega,
    twice_count_two_rows, show μ.rowLen 1 - 2 + 1 = μ.rowLen 1 - 1 by omega,
    show μ.rowLen 1 - 2 + 2 + 2 * (μ.rowLen 0 - μ.rowLen 1) = 2 * μ.rowLen 0 - μ.rowLen 1 by omega]

private theorem durfeeRank_two_rowLen_one {μ : YoungDiagram} (h : durfeeRank μ = 2) :
    2 ≤ μ.rowLen 1 := by
  have hc := (mem_diag_iff_lt_durfeeRank μ 1).mpr (h ▸ (by decide : 1 < 2))
  exact YoungDiagram.mem_iff_lt_rowLen.mp hc

private theorem durfeeRank_transpose (μ : YoungDiagram) : durfeeRank μ.transpose = durfeeRank μ := by
  apply eq_of_lt_iff_lt
  intro k
  rw [← mem_diag_iff_lt_durfeeRank, ← mem_diag_iff_lt_durfeeRank, YoungDiagram.mem_transpose,
    Prod.swap_prod_mk]

/-- For Durfee rank two, the first two row lengths and column lengths determine
the exact subdiagram count by a quartic polynomial. -/
theorem subdiagramCount_durfeeRank_two (μ : YoungDiagram) (h : durfeeRank μ = 2) :
    let a := μ.rowLen 0
    let b := μ.rowLen 1
    let c := μ.colLen 0
    let d := μ.colLen 1
    4 * subdiagramCount μ = 4 + 4 * a * c + (b - 1) * (2 * a - b) * (d - 1) * (2 * c - d) := by
  have hb := durfeeRank_two_rowLen_one h
  have hd := durfeeRank_two_rowLen_one ((durfeeRank_transpose μ).trans h)
  have ha : 0 < μ.rowLen 0 := (by omega : 0 < μ.rowLen 1).trans_le (μ.rowLen_anti 0 1 (by decide))
  have hc : 0 < μ.transpose.rowLen 0 := (by omega : 0 < μ.transpose.rowLen 1).trans_le
    (μ.transpose.rowLen_anti 0 1 (by decide))
  have hA := durfeeArm_two_count μ hb
  have hB := durfeeArm_two_count μ.transpose hd
  have hsum := subdiagramCount_eq_sum_durfee μ
  rw [h] at hsum
  simp only [show 2 + 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    durfeeArm_zero, subdiagramCount_bot, one_mul, durfeeArm_one_count μ ha,
    durfeeArm_one_count μ.transpose hc] at hsum
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose] at hB
  rw [YoungDiagram.rowLen_transpose] at hsum
  dsimp only
  rw [hsum]
  calc
    _ = 4 + 4 * μ.rowLen 0 * μ.colLen 0 +
        (2 * subdiagramCount (durfeeArm μ 2)) * (2 * subdiagramCount (durfeeArm μ.transpose 2)) := by ring
    _ = _ := by rw [hA, hB]; ring

/-- With the second row and column lengths fixed, the exact rank-two count is
equivalent to an affine factorization. -/
theorem subdiagramCount_durfeeRank_two_factorization (μ : YoungDiagram) (h : durfeeRank μ = 2) (n : ℕ) :
    let a : ℤ := μ.rowLen 0
    let b : ℤ := μ.rowLen 1
    let c : ℤ := μ.colLen 0
    let d : ℤ := μ.colLen 1
    let p := (b - 1) * (d - 1)
    subdiagramCount μ = n ↔
      (2 * (p + 1) * a - p * b) * (2 * (p + 1) * c - p * d) =
        4 * (p + 1) * ((n : ℤ) - 1) - p * b * d := by
  let a : ℤ := μ.rowLen 0
  let b : ℤ := μ.rowLen 1
  let c : ℤ := μ.colLen 0
  let d : ℤ := μ.colLen 1
  let p := (b - 1) * (d - 1)
  have hb := durfeeRank_two_rowLen_one h
  have hd : 2 ≤ μ.colLen 1 := by
    simpa only [YoungDiagram.rowLen_transpose] using
      durfeeRank_two_rowLen_one ((durfeeRank_transpose μ).trans h)
  have hab := μ.rowLen_anti 0 1 (by decide)
  have hcd := μ.colLen_anti 0 1 (by decide)
  have hpoly := subdiagramCount_durfeeRank_two μ h
  dsimp only at hpoly
  have he : 4 * (subdiagramCount μ : ℤ) = 4 + 4 * a*c + (b-1)*(2*a-b)*(d-1)*(2*c-d) := by
    have hba : μ.rowLen 1 ≤ 2 * μ.rowLen 0 := by omega
    have hdc : μ.colLen 1 ≤ 2 * μ.colLen 0 := by omega
    have he := congrArg (fun v : ℕ => (v : ℤ)) hpoly
    dsimp only [a,b,c,d]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ μ.rowLen 1 by omega), Nat.cast_sub hba,
      Nat.cast_sub (show 1 ≤ μ.colLen 1 by omega), Nat.cast_sub hdc] using he
  have hp : 0 ≤ p := by
    have hb' : 2 ≤ b := by dsimp only [b]; exact_mod_cast hb
    have hd' : 2 ≤ d := by dsimp only [d]; exact_mod_cast hd
    exact mul_nonneg (by omega) (by omega)
  have hprod : (2 * (p + 1) * a - p * b) * (2 * (p + 1) * c - p * d) =
      4 * (p + 1) * ((subdiagramCount μ : ℤ) - 1) - p * b * d := by
    dsimp only [p]
    linear_combination -((b - 1) * (d - 1) + 1) * he
  change subdiagramCount μ = n ↔
    (2 * (p + 1) * a - p * b) * (2 * (p + 1) * c - p * d) =
      4 * (p + 1) * ((n : ℤ) - 1) - p * b * d
  constructor
  · intro hn
    rwa [hn] at hprod
  · intro heq
    have hcanc : (4 * (p + 1)) * ((subdiagramCount μ : ℤ) - n) = 0 := by
      linear_combination heq - hprod
    have hzero := (mul_eq_zero.mp hcanc).resolve_left (by positivity)
    exact_mod_cast sub_eq_zero.mp hzero

private theorem twoRow_arm_fits {μ : YoungDiagram} {a b : ℕ}
    (hμ : ∀ i < 2, a ≤ μ.rowLen i) : fromRows [a - 2, b - 2] ≤ durfeeArm μ 2 := by
  rintro ⟨i,j⟩ hp
  have hi : i < 2 := by simpa using rowIndex_lt_length hp
  have hj : j < a - 2 := (YoungDiagram.mem_iff_lt_rowLen.mp hp).trans_le
    (by simpa only [rowLen_fromRows_cons] using (fromRows [a - 2,b - 2]).rowLen_anti 0 i (Nat.zero_le _))
  exact mem_durfeeArm.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by have := hμ i hi; omega), hi⟩

private theorem rankTwo_rowLen_from_arm {μ : YoungDiagram} {a b : ℕ} (hμ : durfeeRank μ = 2)
    (hb : 2 ≤ b) (hba : b ≤ a) (h : durfeeArm μ 2 = fromRows [a - 2, b - 2]) :
    μ.rowLen 0 = a ∧ μ.rowLen 1 = b := by
  have hlen (i : ℕ) (hi : i < 2) : μ.rowLen i = 2 + (durfeeArm μ 2).rowLen i := by
    have hbase : 2 ≤ μ.rowLen i := (durfeeRank_two_rowLen_one hμ).trans (μ.rowLen_anti i 1 (by omega))
    have he : (durfeeArm μ 2).rowLen i = μ.rowLen i - 2 := by
      apply eq_of_lt_iff_lt
      intro j
      rw [← YoungDiagram.mem_iff_lt_rowLen, mem_durfeeArm, YoungDiagram.mem_iff_lt_rowLen,
        and_iff_left hi]
      omega
    rw [he]
    omega
  constructor
  · rw [hlen 0 (by decide), h, rowLen_fromRows_cons]
    omega
  · rw [hlen 1 (by decide), h]
    have he : (fromRows [a - 2, b - 2]).rowLen 1 = b - 2 := by
      have hd : (dropFirstRow (fromRows [a-2,b-2])).rowLen 0 = (fromRows [a-2,b-2]).rowLen 1 := by
        apply eq_of_lt_iff_lt
        intro j
        rw [← YoungDiagram.mem_iff_lt_rowLen, mem_dropFirstRow, YoungDiagram.mem_iff_lt_rowLen]
      rw [← hd, rowLen_one_two_rows _ _ (Nat.sub_le_sub_right hba 2)]
    rw [he]
    omega

private theorem exists_rankTwo_with_dimensions {a b c d : ℕ}
    (hb : 2 ≤ b) (hba : b ≤ a) (hd : 2 ≤ d) (hdc : d ≤ c) :
    ∃ μ : YoungDiagram, durfeeRank μ = 2 ∧ μ.rowLen 0 = a ∧ μ.rowLen 1 = b ∧
      μ.colLen 0 = c ∧ μ.colLen 1 = d := by
  let rect := fromRows (List.replicate c a)
  let A := fromRows [a - 2, b - 2]
  let B := fromRows [c - 2, d - 2]
  have hr : 2 ≤ durfeeRank rect := (mem_diag_iff_lt_durfeeRank rect 1).mp
    (mem_replicated_rows.mpr ⟨by omega, by omega⟩)
  have hA : A ≤ durfeeArm rect 2 := twoRow_arm_fits fun i hi => by
    apply Nat.le_of_not_gt
    intro hn
    have hc : (i, rect.rowLen i) ∈ rect := mem_replicated_rows.mpr ⟨by omega, hn⟩
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hc)
  have hB : B ≤ durfeeArm rect.transpose 2 := twoRow_arm_fits fun i hi => by
    apply Nat.le_of_not_gt
    intro hn
    have hc : (i, rect.transpose.rowLen i) ∈ rect.transpose := by
      rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk]
      exact mem_replicated_rows.mpr ⟨hn, by omega⟩
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hc)
  let μ := assembleDurfee rect 2 A B
  have hrank : durfeeRank μ = 2 := durfeeRank_assembleDurfee hr
  have heA : durfeeArm μ 2 = A := durfeeArm_assembleDurfee hA
  have heB : durfeeArm μ.transpose 2 = B := by
    change durfeeArm (assembleDurfee rect 2 A B).transpose 2 = B
    rw [assembleDurfee_transpose, durfeeArm_assembleDurfee hB]
  obtain ⟨ha, hb'⟩ := rankTwo_rowLen_from_arm hrank hb hba heA
  obtain ⟨hc, hd'⟩ := rankTwo_rowLen_from_arm ((durfeeRank_transpose μ).trans hrank) hd hdc heB
  exact ⟨μ, hrank, ha, hb', by simpa only [YoungDiagram.rowLen_transpose] using hc,
    by simpa only [YoungDiagram.rowLen_transpose] using hd'⟩

/-- The quartic equation realizes exactly the counts of diagrams with the given
first two row and column lengths and Durfee rank two. -/
theorem exists_rankTwo_of_count_iff {a b c d n : ℕ}
    (hb : 2 ≤ b) (hba : b ≤ a) (hd : 2 ≤ d) (hdc : d ≤ c) :
    (∃ μ : YoungDiagram, durfeeRank μ = 2 ∧ μ.rowLen 0 = a ∧ μ.rowLen 1 = b ∧
      μ.colLen 0 = c ∧ μ.colLen 1 = d ∧ subdiagramCount μ = n) ↔
      4 * n = 4 + 4 * a * c + (b - 1) * (2 * a - b) * (d - 1) * (2 * c - d) := by
  constructor
  · rintro ⟨μ, hμ, ha, hb', hc, hd', hn⟩
    have he := subdiagramCount_durfeeRank_two μ hμ
    dsimp only at he
    rwa [hn, ha, hb', hc, hd'] at he
  · intro he
    obtain ⟨μ, hμ, ha, hb', hc, hd'⟩ := exists_rankTwo_with_dimensions hb hba hd hdc
    have hcount := subdiagramCount_durfeeRank_two μ hμ
    dsimp only at hcount
    rw [ha, hb', hc, hd', ← he] at hcount
    exact ⟨μ, hμ, ha, hb', hc, hd', Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hcount⟩

/-- Exact factor pairs, with divisibility and size constraints, decide whether a
rank-two diagram of count `n` exists with second row `b` and second column `d`. -/
theorem exists_rankTwo_of_factors_iff {b d n : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) :
    let p : ℤ := ((b : ℤ) - 1) * ((d : ℤ) - 1)
    (∃ μ : YoungDiagram, durfeeRank μ = 2 ∧ μ.rowLen 1 = b ∧ μ.colLen 1 = d ∧
      subdiagramCount μ = n) ↔
      ∃ x y : ℤ,
        x * y = 4 * (p + 1) * ((n : ℤ) - 1) - p * b * d ∧
        2 * (p + 1) ∣ x + p * b ∧ 2 * (p + 1) ∣ y + p * d ∧
        (p + 2) * b ≤ x ∧ (p + 2) * d ≤ y := by
  let p : ℤ := ((b : ℤ) - 1) * ((d : ℤ) - 1)
  let L := 2 * (p + 1)
  have pb : 1 ≤ (b : ℤ) := by exact_mod_cast (show 1 ≤ b by omega)
  have pd : 1 ≤ (d : ℤ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hp : 0 ≤ p := mul_nonneg (by omega) (by omega)
  have hL : 0 < L := by dsimp [L]; positivity
  change (∃ μ : YoungDiagram, durfeeRank μ = 2 ∧ μ.rowLen 1 = b ∧ μ.colLen 1 = d ∧
      subdiagramCount μ = n) ↔
    ∃ x y : ℤ, x * y = 4 * (p + 1) * ((n : ℤ) - 1) - p * b * d ∧
      L ∣ x + p * b ∧ L ∣ y + p * d ∧ (p + 2) * b ≤ x ∧ (p + 2) * d ≤ y
  constructor
  · rintro ⟨μ, hμ, hb', hd', hn⟩
    let a : ℤ := μ.rowLen 0
    let c : ℤ := μ.colLen 0
    have ha : (b : ℤ) ≤ a := by
      dsimp [a]
      exact_mod_cast (hb' ▸ μ.rowLen_anti 0 1 (by decide))
    have hc : (d : ℤ) ≤ c := by
      dsimp [c]
      exact_mod_cast (hd' ▸ μ.colLen_anti 0 1 (by decide))
    refine ⟨L*a-p*b, L*c-p*d, ?_, ⟨a, by ring⟩, ⟨c, by ring⟩, ?_, ?_⟩
    · have he := (subdiagramCount_durfeeRank_two_factorization μ hμ n).mp hn
      rw [hb', hd'] at he
      exact he
    · have h := mul_le_mul_of_nonneg_left ha hL.le
      dsimp only [L] at *
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left hc hL.le
      dsimp only [L] at *
      linarith only [h]
  · rintro ⟨x,y,hprod,⟨a,ha⟩,⟨c,hc⟩,hx,hy⟩
    have hba : (b : ℤ) ≤ a := le_of_mul_le_mul_left (by dsimp only [L] at *; linarith only [ha, hx]) hL
    have hdc : (d : ℤ) ≤ c := le_of_mul_le_mul_left (by dsimp only [L] at *; linarith only [hc, hy]) hL
    have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hc' : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
    obtain ⟨μ, hμ, hma, hmb, hmc, hmd⟩ := exists_rankTwo_with_dimensions hb
      (by exact_mod_cast (ha' ▸ hba)) hd (by exact_mod_cast (hc' ▸ hdc))
    refine ⟨μ, hμ, hmb, hmd, (subdiagramCount_durfeeRank_two_factorization μ hμ n).mpr ?_⟩
    rw [hma, hmb, hmc, hmd, ha', hc']
    change (L*a-p*b) * (L*c-p*d) = _
    rw [show L*a-p*b = x by linarith only [ha], show L*c-p*d = y by linarith only [hc]]
    exact hprod

end RankTwoFactorization

section PositiveOddRationalResidues

private def positiveOddSeedConstant (D T R : ℤ) : ℤ :=
  (D ^ 2 - T ^ 2) * (D ^ 2 + 3 * T ^ 2) - 96 * R * T ^ 3

private def positiveOddSeedOffset (D T K : ℤ) : ℤ :=
  D * ((D + 8 * K) ^ 2 + (D + 8 * K) * D + D ^ 2 + 2 * T ^ 2)

private structure PositiveOddSeedParameters (d r : ℕ) where
  t : ℕ
  k : ℤ
  j : ℤ
  t_large : d < t
  t_odd : Odd t
  j_cases : j = 4 ∨ j = 12
  coprime : IsCoprime (t : ℤ) j
  t_dvd : (t : ℤ) ∣ (d : ℤ) ^ 3 - j
  constant_eq : 8 * k * j = -positiveOddSeedConstant d t r
  three_dvd : ¬ (3 : ℤ) ∣ k ∨
    (¬ (3 : ℤ) ∣ (t : ℤ)) ∧ (3 : ℤ) ∣ positiveOddSeedOffset d t k - j

private theorem odd_square_product_dvd32 {d t : ℕ} (hd : Odd d) (ht : Odd t) :
    (32 : ℤ) ∣ ((d : ℤ)^2 - (t : ℤ)^2) * ((d : ℤ)^2 + 3*(t : ℤ)^2) := by
  have hd8 := odd_square_modEq_one_eight d hd
  have ht8 := odd_square_modEq_one_eight t ht
  have h1 : (8 : ℤ) ∣ (d : ℤ)^2 - (t : ℤ)^2 := Int.modEq_zero_iff_dvd.mp
    ((hd8.sub ht8).trans (by decide))
  have h2 : (4 : ℤ) ∣ (d : ℤ)^2 + 3*(t : ℤ)^2 := Int.modEq_zero_iff_dvd.mp
    (((hd8.add (ht8.mul_left 3)).of_dvd (by decide : (4 : ℤ) ∣ 8)).trans (by decide))
  exact mul_dvd_mul h1 h2

private theorem positiveOddSeedConstant_dvd32 {d t : ℕ} (hd : Odd d) (ht : Odd t) (R : ℤ) :
    (32 : ℤ) ∣ -positiveOddSeedConstant d t R := by
  have hp := odd_square_product_dvd32 hd ht
  have hh : (32 : ℤ) ∣ 96 * R * (t : ℤ)^3 := ((by decide : (32 : ℤ) ∣ 96).mul_right R).mul_right _
  exact hh.sub hp |>.trans (by rw [positiveOddSeedConstant, neg_sub])

private theorem positiveOddSeedOffset_mod_three (D T K : ℤ) :
    positiveOddSeedOffset D T K ≡ D * (K^2 + 2*T^2) [ZMOD 3] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-D*(21*K^2 + 8*D*K + D^2), ?_⟩
  unfold positiveOddSeedOffset
  ring

private theorem odd_isCoprime_four {t : ℕ} (ht : Odd t) : IsCoprime (t : ℤ) 4 := by
  have hc : t.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa only [Nat.two_dvd_ne_zero, Nat.odd_iff] using ht)).symm
  have h : IsCoprime (t : ℤ) (2 : ℤ) := hc.isCoprime
  simpa only [show (2 : ℤ)^2 = 4 by decide] using h.pow_right (n := 2)

private theorem exists_positiveOddSeedParameters (d r : ℕ) (hd3 : 3 ≤ d) (hd : Odd d) :
    Nonempty (PositiveOddSeedParameters d r) := by
  let D : ℤ := d
  let R : ℤ := r
  by_cases hdiv : 3 ∣ d
  · obtain ⟨s, hs⟩ := hdiv
    have hs1 : 1 ≤ s := by omega
    have hso : Odd s := by
      apply Nat.odd_iff.mpr
      have he := Nat.odd_iff.mp hd
      rw [hs, Nat.mul_mod] at he
      simp at he
      omega
    let t := 9*s^3-4
    let T : ℤ := t
    have hs3 : s ≤ s ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by omega : s ≠ 0))
        (by decide : 1 ≤ 3)
    have h9 : 4 ≤ 9*s^3 := by omega
    have ht : T = 9*(s : ℤ)^3-4 := by simp only [T,t,Nat.cast_sub h9,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have htl : d < t := by dsimp [t]; omega
    have htodd : Odd t := Nat.Odd.sub_even h9 ((by decide : Odd (9:ℕ)).mul (hso.pow)) (by decide)
    have ht3 : T ≡ 2 [ZMOD 3] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨2-3*(s:ℤ)^3, ?_⟩
      rw [ht]
      ring
    have htn3 : ¬ (3 : ℤ) ∣ T := by
      intro hh
      have he := (Int.modEq_zero_iff_dvd.mpr hh).symm.trans ht3
      exact (by decide : ¬ (0 : ℤ) ≡ 2 [ZMOD 3]) he
    have htc3 : t.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (fun he => by
      apply htn3
      dsimp only [T]
      exact_mod_cast he)).symm
    have htc : IsCoprime T 12 := by
      rw [show (12:ℤ)=4*3 by decide]
      exact (odd_isCoprime_four htodd).mul_right htc3.isCoprime
    have hD3 : D ≡ 0 [ZMOD 3] := by
      apply Int.modEq_zero_iff_dvd.mpr
      dsimp only [D]
      exact_mod_cast (show 3 ∣ d from ⟨s,hs⟩)
    have hF32 := positiveOddSeedConstant_dvd32 hd htodd R
    have hF3 : (3 : ℤ) ∣ -positiveOddSeedConstant D T R := by
      have he := ((hD3.pow 2).sub (Int.ModEq.refl (T^2))).mul
        ((hD3.pow 2).add ((Int.ModEq.refl (T^2)).mul_left 3))
      have hf : positiveOddSeedConstant D T R ≡ 0 [ZMOD 3] := by
        apply (he.sub_right (96*R*T^3)).trans
        apply Int.modEq_iff_dvd.mpr
        exact ⟨T^4+32*R*T^3, by ring⟩
      exact (Int.modEq_zero_iff_dvd.mp hf).neg_right
    have hF96 : (96 : ℤ) ∣ -positiveOddSeedConstant D T R := by
      simpa only [show (32 : ℤ) * 3 = 96 by decide] using
        (by decide : IsCoprime (32 : ℤ) 3).mul_dvd hF32 hF3
    obtain ⟨k,hk⟩ := hF96
    refine ⟨⟨t,k,12,htl,htodd,Or.inr rfl,htc,?_,?_,Or.inr ⟨htn3,?_⟩⟩⟩
    · change T ∣ D^3-12
      refine ⟨3, ?_⟩
      have hDval : D = 3*(s:ℤ) := by dsimp only [D]; exact_mod_cast hs
      rw [ht,hDval]
      ring
    · change 8*k*12 = -positiveOddSeedConstant D T R
      linarith only [hk]
    · have he : positiveOddSeedOffset D T k ≡ 0 [ZMOD 3] :=
        (positiveOddSeedOffset_mod_three D T k).trans (by
          simpa only [zero_mul] using hD3.mul_right (k^2+2*T^2))
      exact Int.modEq_zero_iff_dvd.mp ((he.sub_right 12).trans (by decide))
  · let t := d^3-4
    let T : ℤ := t
    have hd3' : 4 ≤ d^3 := by
      exact (show 4 ≤ (3:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hd3 3)
    have htl : d < t := by
      dsimp [t]
      have h : d^2 ≥ 9 := Nat.pow_le_pow_left hd3 2
      have hm := Nat.mul_le_mul_right d h
      change 9 * d ≤ d ^ 3 at hm
      omega
    have ht : T = D^3 - 4 := by simp only [T,t,D,Nat.cast_sub hd3',Nat.cast_pow,Nat.cast_ofNat]
    have htodd : Odd t := Nat.Odd.sub_even hd3' hd.pow (by decide)
    have hF32 := positiveOddSeedConstant_dvd32 hd htodd R
    obtain ⟨k,hk⟩ := hF32
    have hK : 8*k*4 = -positiveOddSeedConstant D T R := by change -positiveOddSeedConstant D T R = 32*k at hk; linarith only [hk]
    refine ⟨⟨t,k,4,htl,htodd,Or.inl rfl,odd_isCoprime_four htodd,?_,hK,?_⟩⟩
    · change T ∣ D^3-4
      rw [← ht]
    have hdm : D % 3 = 1 ∨ D % 3 = 2 := by
      have hn : ¬ (3 : ℤ) ∣ D := by dsimp only [D]; exact_mod_cast hdiv
      omega
    rcases hdm with hdm | hdm
    · left
      have hdmod : D ≡ 1 [ZMOD 3] := by simp [Int.ModEq, hdm]
      have htmod : T ≡ 0 [ZMOD 3] := by rw [ht]; exact ((hdmod.pow 3).sub_right 4).trans (by decide)
      have hf : -positiveOddSeedConstant D T R ≡ 2 [ZMOD 3] := by
        unfold positiveOddSeedConstant
        exact ((((hdmod.pow 2).sub (htmod.pow 2)).mul ((hdmod.pow 2).add ((htmod.pow 2).mul_left 3))).sub
          ((htmod.pow 3).mul_left (96*R))).neg.trans (by simp; decide)
      intro hk3
      have he := ((Int.modEq_zero_iff_dvd.mpr hk3).mul_left 8).mul_right 4
      rw [hK] at he
      simp only [mul_zero, zero_mul] at he
      exact (by decide : ¬ (0 : ℤ) ≡ 2 [ZMOD 3]) (he.symm.trans hf)
    · right
      have hdmod : D ≡ 2 [ZMOD 3] := by simp [Int.ModEq, hdm]
      have htmod : T ≡ 1 [ZMOD 3] := by rw [ht]; exact ((hdmod.pow 3).sub_right 4).trans (by decide)
      have htn : ¬ (3 : ℤ) ∣ T := by
        intro hh
        exact (by decide : ¬ (0:ℤ) ≡ 1 [ZMOD 3]) ((Int.modEq_zero_iff_dvd.mpr hh).symm.trans htmod)
      refine ⟨htn, ?_⟩
      have hC96 : 96 * R ≡ 0 [ZMOD 3] := by apply Int.modEq_zero_iff_dvd.mpr; exact (by decide : (3:ℤ) ∣ 96).mul_right R
      have hf : -positiveOddSeedConstant D T R ≡ 0 [ZMOD 3] := by
        unfold positiveOddSeedConstant
        exact ((((hdmod.pow 2).sub (htmod.pow 2)).mul ((hdmod.pow 2).add ((htmod.pow 2).mul_left 3))).sub
          (hC96.mul (htmod.pow 3))).neg.trans (by decide)
      have hkmod : k ≡ 0 [ZMOD 3] := by
        have hh := Int.modEq_zero_iff_dvd.mp hf
        rw [← hK, show 8*k*4 = 32*k by ring] at hh
        exact Int.modEq_zero_iff_dvd.mpr ((by decide : IsCoprime (3:ℤ) 32).dvd_of_dvd_mul_left hh)
      have he := (positiveOddSeedOffset_mod_three D T k).trans
        (hdmod.mul ((hkmod.pow 2).add ((htmod.pow 2).mul_left 2)))
      exact Int.modEq_zero_iff_dvd.mp ((he.sub_right 4).trans (by decide))

private theorem three_isCoprime_of_not_dvd {z : ℤ} (h : ¬ (3 : ℤ) ∣ z) : IsCoprime 3 z := by
  have hr : z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hr with h1 | h2
  · exact ⟨-(z/3), 1, by omega⟩
  · exact ⟨z/3+1, -1, by omega⟩

private theorem three_dvd_cube_add_twice (z : ℤ) : (3 : ℤ) ∣ z * (z^2+2) := by
  apply Int.modEq_zero_iff_dvd.mp
  have hm := (Int.mod_modEq z 3).symm
  have he := hm.mul ((hm.pow 2).add_right 2)
  have h : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases h with h | h | h <;> rw [h] at he <;> exact he.trans (by decide)

private theorem exists_positiveOddSeedWidths (d r : ℕ) (hd3 : 3 ≤ d) (hr : 0 < r)
    (p : PositiveOddSeedParameters d r) :
    ∃ Q X L K : ℤ,
      8 * (p.t:ℤ)^2 ≤ Q ∧ Q + 2 ≤ X ∧ 6 * (d:ℤ)^2 ≤ L ∧ 0 < K ∧
      Q * p.t = (d:ℤ)+8*K ∧ L = 3*(p.t:ℤ)*X - (d:ℤ)*(Q^2+2) ∧
      ((d:ℤ)*Q*(Q^2+2)-96*(r:ℤ)-3*(p.t:ℤ) = 24*K*X) ∧
      3*(p.t:ℤ)^3*X = positiveOddSeedOffset d p.t K - p.j := by
  let D : ℤ := d
  let T : ℤ := p.t
  let R : ℤ := r
  let K := p.k
  let J := p.j
  let F := positiveOddSeedConstant D T R
  let A := positiveOddSeedOffset D T K
  have hD : 3 ≤ D := by dsimp [D]; exact_mod_cast hd3
  have hT : D < T := by dsimp [D,T]; exact_mod_cast p.t_large
  have hTp : 0 < T := by omega
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast (show 1 ≤ r from hr)
  have hJ : 0 < J ∧ J ≤ 12 := by rcases p.j_cases with h | h <;> change p.j = _ at h <;> simp [J,h]
  have hF : 8*K*J = -F := p.constant_eq
  have hbig : 96*T^3 ≤ 8*K*J := by
    have hdiff : 0 ≤ T^2-D^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ T-D by omega) (show 0 ≤ T+D by omega)]
    have hsum : 0 ≤ D^2+3*T^2 := by positivity
    dsimp only [F,positiveOddSeedConstant] at hF
    nlinarith only [hF, mul_nonneg hdiff hsum,
      mul_nonneg (show 0 ≤ R-1 by omega) (show 0 ≤ T^3 by positivity)]
  have hK : 0 < K := by
    by_contra! hh
    have he := mul_nonpos_of_nonpos_of_nonneg hh hJ.1.le
    have htp : 0 < T^3 := by positivity
    nlinarith only [hbig, he, htp]
  have hTJ : IsCoprime T J := p.coprime
  have hTD : IsCoprime T D := by
    obtain ⟨u,hu⟩ := p.t_dvd
    change D^3-J = T*u at hu
    have he : D^3 = J+T*u := by linarith only [hu]
    have hc : IsCoprime T (D^3) := he ▸ hTJ.add_mul_left_right u
    exact (IsCoprime.pow_right_iff (by decide : 0 < 3)).mp hc
  have hTF : T ∣ -F+D^4 := by
    refine ⟨T*(-2*D^2+3*T^2+96*R*T), ?_⟩
    dsimp only [F,positiveOddSeedConstant]
    ring
  have hTK : IsCoprime T (8*K) := by
    obtain ⟨u,hu⟩ := hTF
    have he : -F = -(D^4)+T*u := by linarith only [hu]
    have hc : IsCoprime T (-F) := he ▸ (hTD.pow_right (n := 4)).neg_right.add_mul_left_right u
    exact hc.of_isCoprime_of_dvd_right ⟨J,hF.symm⟩
  have hQT : T ∣ D+8*K := by
    apply hTJ.dvd_of_dvd_mul_right
    have hh := hTF.sub ((show T ∣ D^3-J from p.t_dvd).mul_left D)
    have he : (D+8*K)*J = -F+D^4 - D*(D^3-J) := by linear_combination hF
    rwa [he]
  obtain ⟨Q,hQ⟩ := hQT
  have hQT : Q*T = D+8*K := by linarith only [hQ]
  have hQ8 : 8*T^2 ≤ Q := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < T)
    have hh := mul_le_mul_of_nonneg_left hJ.2 (show 0 ≤ 8*K by positivity)
    nlinarith only [hQT, hbig, hh, hD]
  let U := D*Q*(Q^2+2)-96*R-3*T
  have hU : T^3*U = 8*K*(A-J) := by
    have he : T^3*U = D*(Q*T)*((Q*T)^2+2*T^2)-96*R*T^3-3*T^4 := by dsimp only [U]; ring
    rw [he, hQT]
    dsimp only [A,positiveOddSeedOffset]
    dsimp only [F,positiveOddSeedConstant] at hF
    linear_combination hF
  have hU8 : 8*K ∣ U := (hTK.pow_left (m := 3)).symm.dvd_of_dvd_mul_left (hU ▸ dvd_mul_right _ _)
  have hU3 : (3 : ℤ) ∣ U := by
    unfold U
    simpa only [mul_assoc] using (((three_dvd_cube_add_twice Q).mul_left D).sub
      ((by decide : (3:ℤ)∣96).mul_right R)).sub (dvd_mul_right 3 T)
  have hU24 : 24*K ∣ U := by
    rw [show 24*K = 3*(8*K) by ring]
    rcases p.three_dvd with h3 | ⟨h3,hA⟩
    · exact ((by decide : IsCoprime (3:ℤ) 8).mul_right (three_isCoprime_of_not_dvd h3)).mul_dvd hU3 hU8
    · have hc : IsCoprime (T^3) (3*(8*K)) :=
        ((three_isCoprime_of_not_dvd h3).symm.mul_right hTK).pow_left
      apply hc.symm.dvd_of_dvd_mul_left
      rw [hU, mul_comm 3 (8*K)]
      exact mul_dvd_mul dvd_rfl hA
  obtain ⟨X,hX⟩ := hU24
  have hXA : 3*T^3*X = A-J := by
    have he : 8*K*(3*T^3*X-(A-J))=0 := by linear_combination hU - T^3*hX
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))
  let L := 3*T*X-D*(Q^2+2)
  have hL : 6*D^2 ≤ L := by
    have he : T^2*L = D^2*(Q*T+D)-J := by
      have h0 : T^2*L = 3*T^3*X - D*((Q*T)^2+2*T^2) := by dsimp only [L]; ring
      rw [h0,hXA,hQT]
      dsimp only [A,positiveOddSeedOffset]
      ring
    apply le_of_mul_le_mul_left _ (by positivity : 0 < T^2)
    have h1 : T^2 ≤ T^3 := by
      have he := mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) (sq_nonneg T)
      nlinarith only [he]
    have h2 : 6*T^2 ≤ Q*T := by
      have he := mul_le_mul_of_nonneg_right hQ8 (show 0 ≤ T by omega)
      nlinarith only [he, h1, sq_nonneg T]
    have h3 : J ≤ D^2*D := by
      have hn := mul_le_mul hD hD (by omega) (by omega)
      nlinarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ D by omega), hJ.2, hD]
    nlinarith only [he, h3, mul_le_mul_of_nonneg_left h2 (sq_nonneg D)]
  have hfit : Q+2 ≤ X := by
    have hT2 : T ≤ T^2 := by nlinarith only [mul_nonneg (show 0 ≤ T-1 by omega) (show 0 ≤ T by omega)]
    have hQQ : 6*T ≤ Q := by omega
    have hQ2 : 2 ≤ Q := by omega
    have hh1 : 3*T*(Q+2) ≤ Q^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hQQ (show 0 ≤ Q by omega),
        mul_nonneg (show 0 ≤ Q-2 by omega) (show 0 ≤ T by omega)]
    have hh2 : Q^2 ≤ D*(Q^2+2) := by
      nlinarith only [mul_nonneg (show 0 ≤ D-1 by omega) (sq_nonneg Q), hD]
    have hh3 : D*(Q^2+2) ≤ 3*T*X := by
      dsimp only [L] at hL
      nlinarith only [hL, sq_nonneg D]
    exact le_of_mul_le_mul_left (hh1.trans (hh2.trans hh3)) (by positivity)
  exact ⟨Q,X,L,K,hQ8,hfit,hL,hK,hQT,rfl,hX,hXA⟩

private theorem recover_positive_seed_rows {Q X : ℤ} (hQ : 1 ≤ Q) (hX : Q+2 ≤ X)
    (hqodd : Q%2=1) (hXQ : X+Q ≡ 4 [ZMOD 8]) :
    ∃ a b : ℕ, b ≤ a ∧ Q=2*(b:ℤ)+1 ∧ X=4*((a:ℤ)+1)-Q := by
  let b := ((Q-1)/2).toNat
  have hb : Q = 2*(b:ℤ)+1 := by
    dsimp only [b]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  obtain ⟨v,hv⟩ := hXQ.symm.dvd
  let a := 2*v.toNat
  have ha : X = 4*((a:ℤ)+1)-Q := by
    dsimp only [a]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  exact ⟨a,b,by omega,hb,ha⟩

private theorem recover_positiveOddSeedRows (d r : ℕ) (hd : Odd d) (p : PositiveOddSeedParameters d r)
    {Q X K : ℤ} (hQ : 1 ≤ Q) (hX : Q + 2 ≤ X) (hqt : Q * (p.t:ℤ) = (d:ℤ)+8*K)
    (hXA : 3*(p.t:ℤ)^3*X = positiveOddSeedOffset d p.t K-p.j) :
    ∃ a b : ℕ, b ≤ a ∧ Q = 2*(b:ℤ)+1 ∧ X = 4*((a:ℤ)+1)-Q ∧
      (d:ℤ)*(X+2*Q-4) ≡ (p.t:ℤ) [ZMOD 8] := by
  let D : ℤ := d
  let T : ℤ := p.t
  let J := p.j
  let A := positiveOddSeedOffset D T K
  let U := 3*T^3
  change Q*T = D+8*K at hqt
  change U*X = A-J at hXA
  have ht8 : T^2 ≡ 1 [ZMOD 8] := odd_square_modEq_one_eight p.t p.t_odd
  have hd8 : D^2 ≡ 1 [ZMOD 8] := odd_square_modEq_one_eight d hd
  have hj8 : J ≡ 4 [ZMOD 8] := by rcases p.j_cases with h | h <;> simp only [J,h] <;> decide
  have hb8 : D+8*K ≡ D [ZMOD 8] := Int.modEq_iff_dvd.mpr ⟨-K,by ring⟩
  have hqt8 : Q*T ≡ D [ZMOD 8] := hqt ▸ hb8
  have hq8 : Q ≡ D*T [ZMOD 8] := by
    have he : Q*T*T ≡ Q [ZMOD 8] := by
      simpa only [mul_assoc, ← pow_two, mul_one] using ht8.mul_left Q
    exact he.symm.trans (hqt8.mul_right T)
  have hdq8 : D*Q ≡ T [ZMOD 8] := by
    have h := (hq8.mul_left D).trans (by simpa only [mul_assoc,pow_two,one_mul] using hd8.mul_right T)
    exact h
  have hA : A ≡ 5*D [ZMOD 8] := by
    have hh := (((hb8.pow 2).add (hb8.mul_right D)).add (Int.ModEq.refl (D^2))).add (ht8.mul_left 2)
    have h0 : D^2+D*D+D^2+2*1 = 3*D^2+2 := by ring
    rw [h0] at hh
    have hp : 3*D^2+2 ≡ 5 [ZMOD 8] := by simpa using (hd8.mul_left 3).add_right 2
    simpa only [A,positiveOddSeedOffset,mul_comm D 5] using (hh.trans hp).mul_left D
  have hXQ : X+Q ≡ 4 [ZMOD 8] := by
    have h1 : U*(X+Q) = A-J+3*T^2*(Q*T) := by dsimp only [U] at *; linear_combination hXA
    have h2 : 3*T^2*(Q*T) ≡ 3*D [ZMOD 8] := by simpa only [mul_assoc,one_mul] using (ht8.mul hqt8).mul_left 3
    have hUmod : U*(X+Q) ≡ 4 [ZMOD 8] := by
      rw [h1]
      refine (((hA.sub hj8).add h2)).trans ?_
      apply Int.modEq_iff_dvd.mpr
      exact ⟨1-D,by ring⟩
    have hUsq : U*U ≡ 1 [ZMOD 8] := by
      have he := (ht8.pow 3).mul_left 9
      have hh : U*U = 9*(T^2)^3 := by dsimp only [U]; ring
      rw [hh]
      exact he.trans (by decide)
    have hU4 : U*4 ≡ 4 [ZMOD 8] := by
      obtain ⟨v,hv⟩ := odd_iff_exists_bit1.mp p.t_odd
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(12*(v:ℤ)^3+18*(v:ℤ)^2+9*(v:ℤ)+1), ?_⟩
      dsimp only [U,T]
      rw [hv]
      push_cast
      ring
    have hLHS : (U*U)*(X+Q) ≡ X+Q [ZMOD 8] := by simpa only [one_mul] using hUsq.mul_right (X+Q)
    have hRHS : (U*U)*4 ≡ 4 [ZMOD 8] := by simpa only [one_mul] using hUsq.mul_right 4
    have hh : (U*U)*(X+Q) ≡ (U*U)*4 [ZMOD 8] := by
      simpa only [mul_assoc] using (hUmod.trans hU4.symm).mul_left U
    exact hLHS.symm.trans (hh.trans hRHS)
  have hqodd : Q % 2 = 1 := by
    have hd2 : D ≡ 1 [ZMOD 2] := Int.natCast_modEq_iff.mpr (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 2)] using (Nat.odd_iff.mp hd))
    have ht2 : T ≡ 1 [ZMOD 2] := Int.natCast_modEq_iff.mpr (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 2)] using (Nat.odd_iff.mp p.t_odd))
    have h := (hq8.of_dvd (by decide : (2:ℤ)∣8)).trans (hd2.mul ht2)
    exact h
  obtain ⟨a,b,hab,hb,ha⟩ := recover_positive_seed_rows hQ hX hqodd hXQ
  refine ⟨a,b,hab,hb,ha,?_⟩
  have h1 : X+2*Q-4 ≡ Q [ZMOD 8] := by
    convert hXQ.add_right (Q-4) using 1 <;> ring
  exact (h1.mul_left D).trans hdq8

set_option maxHeartbeats 800000 in
private theorem assemble_rational_seed (d : ℕ) (r : ℤ) (a b : ℕ) (hab : b ≤ a)
    (hd : 0 < d) (hc : d.Coprime r.natAbs) (Q X L T K : ℤ)
    (hQ : 1 ≤ Q) (hfit : Q+2 ≤ X) (hL : 0 ≤ L) (hTp : 0 < T) (hTX : T ≤ (d:ℤ)*X)
    (hQB : Q=2*(b:ℤ)+1) (hAX : X=4*((a:ℤ)+1)-Q)
    (hQT : Q*T=(d:ℤ)+8*K) (hLX : L=3*T*X-(d:ℤ)*(Q^2+2))
    (hXE : (d:ℤ)*Q*(Q^2+2)-96*r-3*T=24*K*X)
    (hCong : (d:ℤ)*(X+2*Q-4) ≡ T [ZMOD 8]) :
    ∃ s : ThreeRowScaledCore d (-r), s.l=L ∧
      (subdiagramCount (fromRows [s.a,s.b,1])).Coprime d := by
  let D : ℤ := d
  have hDp : 0 < D := by dsimp only [D]; exact_mod_cast hd
  change Q*T=D+8*K at hQT
  change L=3*T*X-D*(Q^2+2) at hLX
  change D*Q*(Q^2+2)-96*r-3*T=24*K*X at hXE
  have hY : 3*D*X-96*r-L*Q=3*T := by
    rw [hLX]
    linear_combination hXE - 3*X*hQT
  let s : ThreeRowScaledCore d (-r) := {
    a := a, b := b, l := L, fits := hab
    equation := by
      dsimp only [threeRowsScaledEquation]
      rw [← hQB, ← hAX]
      change X*(3*D*X+96*(-r)-L*Q) = D*Q^2+L+2*D
      rw [show 3*D*X+96*(-r)-L*Q=3*T by linarith only [hY]]
      linear_combination -hLX
    orbit_x_pos := by
      rw [← hQB]
      change 0 < (L^2+12*D^2)*Q-96*(-r)*L
      have hQp : 0 < Q := by omega
      have hh : 0 < 12*D^2*Q := by positivity
      calc
        0 < L*(3*D*X-3*T)+12*D^2*Q :=
          add_pos_of_nonneg_of_pos (mul_nonneg hL (by linarith only [hTX])) hh
        _ = _ := by linear_combination L*hY
    orbit_y_pos := by
      rw [← hQB,← hAX]
      change 0 < 6*D*X+96*(-r)-L*Q
      have hh : 0 ≤ D*X := mul_nonneg (by omega) (by omega)
      linarith only [hY,hh,hTp]
    congruence := by
      rw [← hQB]
      obtain ⟨v,hv⟩ := hCong.dvd
      change T-D*(X+2*Q-4)=8*v at hv
      exact ⟨-v,by dsimp [D] at *; linear_combination -hY - 3*hv⟩
  }
  let M := subdiagramCount (fromRows [a,b,1])
  have hM : 4*(M:ℤ) = Q*X+1 := by
    have hh : (M:ℤ)+(b:ℤ)*((b:ℤ)+1) = ((a:ℤ)+1)*(2*(b:ℤ)+1) := by
      exact_mod_cast (three_rows_moments a b hab).1
    rw [← hQB] at hh
    have he : Q^2-1 = 4*(b:ℤ)*((b:ℤ)+1) := by rw [hQB]; ring
    linear_combination 4*hh-Q*hAX+he
  have hKm : K*(M:ℤ) = D*(threeRowConstant b:ℤ)-r*Q := by
    have hC : 96*(threeRowConstant b:ℤ) = (Q^2-1)*(Q^2+3) := by
      rw [hQB]
      exact threeRowConstant_eq b
    have he : 96*(K*(M:ℤ)-D*(threeRowConstant b:ℤ)+r*Q) = 0 := by
      linear_combination 24*K*hM - Q*hXE - 3*hQT - D*hC
    linarith only [he]
  have hcop : d.Coprime M := by
    by_contra hn
    obtain ⟨q,hqp,hqd,hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hqmZ : (q:ℤ) ∣ (M:ℤ) := Int.natCast_dvd_natCast.mpr hqm
    have hqdZ : (q:ℤ) ∣ D := Int.natCast_dvd_natCast.mpr hqd
    have hMQ : IsCoprime (M:ℤ) Q := ⟨4,-X,by linear_combination hM⟩
    have hqQ := hMQ.of_isCoprime_of_dvd_left hqmZ
    have hh : (q:ℤ) ∣ r*Q := by
      have he : r*Q = D*(threeRowConstant b:ℤ)-K*(M:ℤ) := by linarith only [hKm]
      rw [he]
      exact (hqdZ.mul_right _).sub (hqmZ.mul_left _)
    have hqr : q ∣ r.natAbs := Int.natCast_dvd.mp (hqQ.dvd_of_dvd_mul_right hh)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hqp,hqd,hqr⟩) hc
  exact ⟨s,rfl,hcop.symm⟩

set_option maxHeartbeats 800000 in
private theorem exists_positive_odd_rational_seed (d r : ℕ) (hd3 : 3 ≤ d) (hd : Odd d)
    (hr : 0 < r) (hc : d.Coprime r) :
    ∃ s : ThreeRowScaledSeed d (-(r:ℤ)), (subdiagramCount (fromRows [s.a,s.b,1])).Coprime d := by
  obtain ⟨p⟩ := exists_positiveOddSeedParameters d r hd3 hd
  obtain ⟨Q,X,L,K,hQ8,hfit,hL,hK,hQT,hLX,hXE,hXA⟩ := exists_positiveOddSeedWidths d r hd3 hr p
  let D : ℤ := d
  let T : ℤ := p.t
  let R : ℤ := r
  have hD : 3 ≤ D := by dsimp only [D]; exact_mod_cast hd3
  have hT : D < T := by dsimp only [D,T]; exact_mod_cast p.t_large
  change 8*T^2 ≤ Q at hQ8
  have hT2 : T ≤ T^2 := by nlinarith only [mul_nonneg (show 0 ≤ T-1 by omega) (show 0 ≤ T by omega)]
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨a,b,hab,hQB,hAX,hCong⟩ := recover_positiveOddSeedRows d r hd p hQ1 hfit hQT hXA
  change Q*T=D+8*K at hQT
  change L=3*T*X-D*(Q^2+2) at hLX
  change D*Q*(Q^2+2)-96*R-3*T=24*K*X at hXE
  have hL0 : 0 ≤ L := (mul_nonneg (by decide) (sq_nonneg D)).trans hL
  have hTX : T ≤ D*X := by
    nlinarith only [mul_nonneg (show 0 ≤ D-1 by omega) (show 0 ≤ X by omega),hQ8,hfit,hT2,hT,hD]
  obtain ⟨s,hs,hcop⟩ := assemble_rational_seed d (r:ℤ) a b hab hd.pos
    (by simpa only [Int.natAbs_natCast] using hc) Q X L T K
    hQ1 hfit hL0 (by omega) hTX hQB hAX hQT hLX hXE hCong
  exact ⟨⟨s,hs.symm ▸ hL⟩,hcop⟩

/-- Each reduced positive rational with an odd denominator greater than one has
infinitely many matching tails with periods coprime to its denominator. -/
theorem infinite_positive_odd_rational_matches (d r : ℕ) (hd1 : 1 < d) (hd : Odd d)
    (hr : 0 < r) (hc : d.Coprime r) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d : ℤ) * (tailBase μ : ℤ) ≡ (r : ℤ) [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  have hd3 : 3 ≤ d := by have := Nat.odd_iff.mp hd; omega
  obtain ⟨s,hs⟩ := exists_positive_odd_rational_seed d r hd3 hd hr hc
  apply (infinite_scaled_lifts s hd.pos d hd.pos).mono
  rintro μ ⟨he,hm⟩
  exact ⟨hm.gcd_eq.symm.trans hs, by simpa only [neg_neg] using he⟩

/-- Each reduced rational with odd denominator is matched by infinitely many
tails whose periods are coprime to the denominator. -/
theorem infinite_odd_rational_matches (d : ℕ) (z : ℤ) (hd : Odd d) (hc : d.Coprime z.natAbs) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d : ℤ) * (tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  by_cases h1 : d = 1
  · subst d
    apply (infinite_integer_profile_matches z).mono
    intro μ hm
    exact ⟨by simp, by simpa only [Nat.cast_one, one_mul] using (profileMatches_integer_iff z μ).mp hm⟩
  have hd1 : 1 < d := by have := hd.pos; omega
  cases z with
  | ofNat r =>
    change d.Coprime r at hc
    have hr : 0 < r := by
      by_contra! hn
      have hz : r = 0 := by omega
      rw [hz, Nat.coprime_zero_right] at hc
      exact h1 hc
    exact infinite_positive_odd_rational_matches d r hd1 hd hr hc
  | negSucc r =>
    change d.Coprime (r+1) at hc
    rw [show Int.negSucc r = -((r+1:ℕ):ℤ) by simp [Int.negSucc_eq]]
    exact infinite_negative_odd_rational_matches d (r+1) hd (by omega) hc

/-- The components at primes dividing the odd denominator may be arbitrary.
Agreement with the rational elsewhere still gives infinitely many matching tails. -/
theorem infinite_profile_matches_agree_with_odd_rational (P : ResidueProfile) (d : ℕ) (z : ℤ)
    (hd : Odd d) (hc : d.Coprime z.natAbs)
    (hP : ∀ m : ℕ, 0 < m → m.Coprime d → (d : ℤ) * (P.value m : ℤ) ≡ z [ZMOD (m : ℤ)]) :
    {μ | profileMatches P μ}.Infinite := by
  apply (infinite_odd_rational_matches d z hd hc).mono
  rintro μ ⟨hm,he⟩
  exact profileMatches_of_scaled_modEq P hm he (hP _ (count_pos μ) hm)

open Filter in
/-- The fibers grow along any diverging sequence with eventual agreement with
a reduced rational of odd denominator at each modulus coprime to the denominator. -/
theorem tendsto_fiber_along_odd_rational {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (d : ℕ) (z : ℤ) (hd : Odd d) (hc : d.Coprime z.natAbs) (hf : Tendsto f l atTop)
    (h : ∀ m : ℕ, 0 < m → m.Coprime d → ∀ᶠ i in l, (d : ℤ)*(f i:ℤ) ≡ z [ZMOD (m:ℤ)]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  apply tendsto_fiber_of_eventual_tail_matches (infinite_odd_rational_matches d z hd hc) hf
  rintro μ ⟨hm,he⟩
  filter_upwards [h _ (count_pos μ) hm] with i hi
  exact tailMatches_of_scaled_modEq hm he hi

end PositiveOddRationalResidues

section EvenDenominatorResidues

private theorem threeRow_period_odd {a b : ℕ} (hba : b ≤ a) (ha : Even a) :
    Odd (subdiagramCount (fromRows [a,b,1])) := by
  let M := subdiagramCount (fromRows [a,b,1])
  have hm : M+b*(b+1)=(a+1)*(2*b+1) := (three_rows_moments a b hba).1
  have ho : Odd ((a+1)*(2*b+1)) := (ha.add_odd (by decide : Odd (1:ℕ))).mul
    (odd_iff_exists_bit1.mpr ⟨b,rfl⟩)
  have hS : Odd (M+b*(b+1)) := hm ▸ ho
  have hh := Nat.Odd.sub_even (Nat.le_add_left (b*(b+1)) M) hS (Nat.even_mul_succ_self b)
  simpa only [Nat.add_sub_cancel] using hh

private theorem infinite_scaled_lifts_power_two {k : ℕ} {z : ℤ}
    (s : ThreeRowScaledSeed (2 ^ k) z) (ha : Even s.a) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime (2 ^ k) ∧
      ((2 ^ k : ℕ) : ℤ) * (tailBase μ : ℤ) ≡ -z [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  have hpow : 0 < (2:ℕ)^k := by positivity
  apply (infinite_scaled_lifts s hpow (2^k) hpow).mono
  rintro μ ⟨he, hm⟩
  have hodd := threeRow_period_odd s.fits ha
  have hc := ((Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa only [Nat.two_dvd_ne_zero, Nat.odd_iff] using hodd)).symm).pow_right k
  exact ⟨hm.gcd_eq.symm.trans hc, he⟩

private def positiveQuarterSeed (r : ℕ) (hr : 0 < r) : ThreeRowScaledSeed 4 (-(r:ℤ)) where
  a := 14+71*r+81*r^2
  b := 9+27*r
  l := 24+72*(r:ℤ)
  hl := by
    have hz : 1 ≤ (r:ℤ) := by exact_mod_cast (show 1 ≤ r from hr)
    norm_num
    omega
  fits := by nlinarith only [Nat.zero_le r, Nat.zero_le (r^2)]
  equation := by simp only [threeRowsScaledEquation]; push_cast; ring
  orbit_x_pos := by simp only [mul_neg, neg_mul, sub_neg_eq_add]; positivity
  orbit_y_pos := by push_cast; nlinarith only [sq_nonneg (r:ℤ), show 0 ≤ (r:ℤ) by positivity]
  congruence := by
    refine ⟨36+169*(r:ℤ)+162*(r:ℤ)^2, ?_⟩
    push_cast
    ring

/-- Every positive quarter-integer has infinitely many matching tails with odd periods. -/
theorem infinite_positive_quarter_matches (r : ℕ) (hr : 0 < r) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime 4 ∧
      4 * (tailBase μ : ℤ) ≡ (r:ℤ) [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  let s := positiveQuarterSeed r hr
  obtain ⟨v,hv⟩ := Nat.even_mul_succ_self r
  have ha : Even s.a := by
    refine ⟨7+35*r+40*r^2+v, ?_⟩
    change 14+71*r+81*r^2 = _
    nlinarith only [hv]
  simpa only [show (2:ℕ)^2=4 by decide, Nat.cast_ofNat, neg_neg] using
    (infinite_scaled_lifts_power_two (k := 2) s ha)

private def positiveEighthSeed (s : ℕ) (hs : 2 ≤ s) : ThreeRowScaledSeed 8 (-((2*s+1:ℕ):ℤ)) := by
  let a := 15*s^2*(10*s-1)+5*s
  let b := 3*s*(10*s-1)
  let L := 240*(s:ℤ)-24
  have hs10 : 1 ≤ 10*s := by omega
  have hz : 2 ≤ (s:ℤ) := by exact_mod_cast hs
  have hfit : b ≤ a := by
    have he : 15*s^2*(10*s-1) = (5*s)*b := by dsimp only [b]; ring
    dsimp only [a]
    rw [he]
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)
  let Q : ℤ := 2*(b:ℤ)+1
  let X : ℤ := 4*((a:ℤ)+1)-Q
  have hY : 24*X-96*((2*s+1:ℕ):ℤ)-L*Q = 48*(s:ℤ) := by
    dsimp only [X,Q,a,b,L]
    push_cast [Nat.cast_sub hs10]
    ring
  have hL : 384 ≤ L := by dsimp only [L]; omega
  have hLp : 0 < L := by omega
  have hQp : 0 < Q := by dsimp only [Q]; positivity
  have hXp : 0 < X := by
    have hf : (b:ℤ) ≤ a := by exact_mod_cast hfit
    dsimp only [X,Q]
    omega
  exact {
    a := a, b := b, l := L, hl := hL, fits := hfit
    equation := by
      dsimp only [threeRowsScaledEquation]
      change X*(3*8*X+96*(-((2*s+1:ℕ):ℤ))-L*Q) = 8*Q^2+L+2*8
      rw [show 3*8*X+96*(-((2*s+1:ℕ):ℤ))-L*Q=48*(s:ℤ) by linarith only [hY]]
      dsimp only [X,Q,a,b,L]
      push_cast [Nat.cast_sub hs10]
      ring
    orbit_x_pos := by
      change 0 < (L^2+12*8^2)*Q-96*(-((2*s+1:ℕ):ℤ))*L
      have h : 0 < (L^2+12*8^2)*Q+96*((2*s+1:ℕ):ℤ)*L := by positivity
      linarith only [h]
    orbit_y_pos := by
      change 0 < 6*8*X+96*(-((2*s+1:ℕ):ℤ))-L*Q
      linarith only [hY,hXp,hz]
    congruence := by
      change (24:ℤ) ∣ (L+6*8)*Q-96*(-((2*s+1:ℕ):ℤ))-12*8
      exact ⟨X+2*Q-4-2*(s:ℤ),by linear_combination -hY⟩
  }

private theorem positiveEighthSeed_even (s : ℕ) (hs : 2 ≤ s) : Even (positiveEighthSeed s hs).a := by
  obtain ⟨v,hv⟩ := Nat.even_mul_succ_self s
  refine ⟨5*s^2*(15*s-2)+5*v, ?_⟩
  change 15*s^2*(10*s-1)+5*s = _
  apply Int.ofNat.inj
  have hs10 : 1 ≤ 10*s := by omega
  have hs15 : 2 ≤ 15*s := by omega
  have he : (s:ℤ)*((s:ℤ)+1) = (v:ℤ)+(v:ℤ) := by exact_mod_cast hv
  change ((15*s^2*(10*s-1)+5*s:ℕ):ℤ) =
    ((5*s^2*(15*s-2)+5*v + (5*s^2*(15*s-2)+5*v):ℕ):ℤ)
  push_cast [Nat.cast_sub hs10,Nat.cast_sub hs15]
  linear_combination 5*he

private def eighthOneSeed : ThreeRowScaledSeed 8 (-1) where
  a := 4578356
  b := 178354
  l := 1208
  hl := by decide
  fits := by decide
  equation := by norm_num [threeRowsScaledEquation]
  orbit_x_pos := by decide
  orbit_y_pos := by decide
  congruence := by decide

private def eighthThreeSeed : ThreeRowScaledSeed 8 (-3) where
  a := 22118978
  b := 587194
  l := 1784
  hl := by decide
  fits := by decide
  equation := by norm_num [threeRowsScaledEquation]
  orbit_x_pos := by decide
  orbit_y_pos := by decide
  congruence := by decide

/-- A positive rational of reduced denominator eight has infinitely many matching
tails, all with odd periods. -/
theorem infinite_positive_eighth_matches (r : ℕ) (hr : Odd r) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime 8 ∧
      8 * (tailBase μ : ℤ) ≡ (r:ℤ) [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  obtain ⟨s, hs⟩ := odd_iff_exists_bit1.mp hr
  by_cases h0 : s = 0
  · rw [hs,h0]
    change {μ : YoungDiagram | (subdiagramCount μ).Coprime 8 ∧
      8 * (tailBase μ : ℤ) ≡ 1 [ZMOD (subdiagramCount μ : ℤ)]}.Infinite
    simpa only [show (2:ℕ)^3=8 by decide, Nat.cast_ofNat, neg_neg] using
      (infinite_scaled_lifts_power_two (k := 3) eighthOneSeed (by decide))
  by_cases h1 : s = 1
  · rw [hs,h1]
    change {μ : YoungDiagram | (subdiagramCount μ).Coprime 8 ∧
      8 * (tailBase μ : ℤ) ≡ 3 [ZMOD (subdiagramCount μ : ℤ)]}.Infinite
    simpa only [show (2:ℕ)^3=8 by decide, Nat.cast_ofNat, neg_neg] using
      (infinite_scaled_lifts_power_two (k := 3) eighthThreeSeed (by decide))
  have hh : 2 ≤ s := by omega
  rw [hs]
  simpa only [show (2:ℕ)^3=8 by decide, Nat.cast_ofNat, neg_neg] using
    (infinite_scaled_lifts_power_two (k := 3) (positiveEighthSeed s hh) (positiveEighthSeed_even s hh))

private theorem three_dvd_of_dvd_square {x : ℤ} (hx : (3:ℤ) ∣ x^2) : (3:ℤ) ∣ x := by
  by_contra hn
  have hu : x%3=1 ∨ x%3=2 := by omega
  have hv := ((Int.mod_modEq x 3).symm.pow 2).symm.trans (Int.modEq_zero_iff_dvd.mpr hx)
  rcases hu with hu | hu <;> rw [hu] at hv <;> exact (by decide : ¬ (1:ℤ) ≡ 0 [ZMOD 3])
    ((by decide : (1:ℤ) ≡ _ [ZMOD 3]).trans hv)

private theorem nonsquare_of_three_dvd_l {d l : ℤ} (hd : ¬ (3:ℤ) ∣ d) (hl : (3:ℤ) ∣ l) :
    ¬ IsSquare (l^2+12*d^2) := by
  rintro ⟨x,hx⟩
  have hx' : l^2+12*d^2=x^2 := by simpa only [pow_two] using hx
  have hsum : (3:ℤ) ∣ l^2+12*d^2 := by
    rw [pow_two l]
    exact (hl.mul_right l).add ((by decide : (3:ℤ)∣12).mul_right (d^2))
  have hx3 : (3:ℤ) ∣ x := three_dvd_of_dvd_square (hx' ▸ hsum)
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hx3
  have he : 4*d^2 = 3*(b^2-a^2) := by
    rw [ha,hb] at hx'
    have hh : 3*(4*d^2-3*(b^2-a^2))=0 := by linear_combination hx'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by decide))
  have h : (3:ℤ) ∣ 4*d^2 := ⟨_,he⟩
  exact hd (three_dvd_of_dvd_square ((by decide : IsCoprime (3:ℤ) 4).dvd_of_dvd_mul_left h))

private def negativeEvenDenominatorSeed (d r : ℕ) (hd : 4 ≤ d) (heven : Even d) (hr : 0 < r) :
    ThreeRowScaledCore d (r:ℤ) := by
  let a := r-1
  let L := (12*(d:ℤ)+96)*(r:ℤ)-6*(d:ℤ)-24
  have hD : 4 ≤ (d:ℤ) := by exact_mod_cast hd
  have hR : 1 ≤ (r:ℤ) := by exact_mod_cast (show 1 ≤ r from hr)
  have hpos : 0 ≤ L-96*(r:ℤ) := by
    dsimp only [L]
    nlinarith only [hD,mul_nonneg (show 0 ≤ (d:ℤ) by omega) (show 0 ≤ (r:ℤ)-1 by omega)]
  have ha : (a:ℤ) = (r:ℤ)-1 := Int.natCast_sub hr
  refine {
    a := a, b := 0, l := L, fits := Nat.zero_le _,
    equation := ?_, orbit_x_pos := ?_, orbit_y_pos := ?_, congruence := ?_
  }
  · dsimp only [threeRowsScaledEquation]
    rw [ha]
    dsimp only [L]
    push_cast
    ring
  · change 0 < (L^2+12*(d:ℤ)^2)*1-96*(r:ℤ)*L
    have hh : 0 ≤ L := by linarith only [hpos,hR]
    nlinarith only [mul_nonneg hh hpos, sq_pos_of_ne_zero (show (d:ℤ)≠0 by omega)]
  · simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
    rw [ha]
    dsimp only [L]
    nlinarith only [mul_nonneg (show 0 ≤ (d:ℤ) by omega) (show 0 ≤ (r:ℤ) by omega)]
  · change (24:ℤ) ∣ (L+6*(d:ℤ))*1-96*(r:ℤ)-12*(d:ℤ)
    obtain ⟨v,hv⟩ := even_iff_two_dvd.mp heven
    have he : (d:ℤ)=2*(v:ℤ) := by exact_mod_cast hv
    exact ⟨(v:ℤ)*((r:ℤ)-1)-1,by dsimp only [L]; rw [he]; ring⟩

private theorem infinite_negative_even_rational_matches_of_nonsquare (d r : ℕ) (hd : 4 ≤ d)
    (heven : Even d) (hr : 0 < r) (hcop : d.Coprime r) (hsq : ¬ IsSquare (((12*(d:ℤ)+96)*(r:ℤ)-6*(d:ℤ)-24)^2+12*(d:ℤ)^2)) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ) * (tailBase μ : ℤ) ≡ -(r:ℤ) [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  let s := negativeEvenDenominatorSeed d r hd heven hr
  have hdZ : 0 < (d:ℤ) := by exact_mod_cast (show 0 < d by omega)
  have hrZ : 1 ≤ (r:ℤ) := by exact_mod_cast (show 1 ≤ r from hr)
  have hl : 6*(d:ℤ) ≤ s.l := by
    change 6*(d:ℤ) ≤ (12*(d:ℤ)+96)*(r:ℤ)-6*(d:ℤ)-24
    nlinarith only [hrZ,mul_nonneg hdZ.le (show 0 ≤ (r:ℤ)-1 by omega)]
  have hdpos : 0 < d := by omega
  apply (infinite_scaled_lifts_from_discriminant s hdpos hl hsq d hdpos).mono
  rintro μ ⟨ha,hm⟩
  have hcount : subdiagramCount (fromRows [s.a,s.b,1]) = r := by
    change subdiagramCount (fromRows [r-1,0,1]) = r
    have he := (three_rows_moments (r-1) 0 (Nat.zero_le _)).1
    simpa [Nat.sub_add_cancel hr] using he
  have hseed : (subdiagramCount (fromRows [s.a,s.b,1])).Coprime d := by rw [hcount]; exact hcop.symm
  exact ⟨hm.gcd_eq.symm.trans hseed, ha⟩

/-- A reduced negative rational with even denominator has infinitely many matches
with coprime periods if the denominator is prime to three or at most twice the numerator. -/
theorem infinite_negative_even_rational_matches (d r : ℕ) (hd : 4 ≤ d)
    (heven : Even d) (hr : 0 < r) (hcop : d.Coprime r) (hcover : (¬ 3 ∣ d) ∨ d ≤ 2*r) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ) * (tailBase μ : ℤ) ≡ -(r:ℤ) [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  let s := negativeEvenDenominatorSeed d r hd heven hr
  have hdZ : 0 < (d:ℤ) := by exact_mod_cast (show 0 < d by omega)
  have hrZ : 1 ≤ (r:ℤ) := by exact_mod_cast (show 1 ≤ r from hr)
  have hl3 : (3:ℤ) ∣ s.l := by
    change (3:ℤ) ∣ (12*(d:ℤ)+96)*(r:ℤ)-6*(d:ℤ)-24
    exact ⟨(4*(d:ℤ)+32)*(r:ℤ)-2*(d:ℤ)-8,by ring⟩
  have hsq : ¬ IsSquare (s.l^2+12*(d:ℤ)^2) := by
    rcases hcover with hthree | hlarge
    · exact nonsquare_of_three_dvd_l (show ¬ (3:ℤ) ∣ (d:ℤ) by exact_mod_cast hthree) hl3
    · have hlargeZ : (d:ℤ) ≤ 2*(r:ℤ) := by exact_mod_cast hlarge
      have hlq : 6*(d:ℤ)^2 ≤ s.l := by
        change 6*(d:ℤ)^2 ≤ (12*(d:ℤ)+96)*(r:ℤ)-6*(d:ℤ)-24
        nlinarith only [hlargeZ,hrZ,mul_le_mul_of_nonneg_left hlargeZ hdZ.le]
      exact scaled_discriminant_not_square hdZ hlq
  exact infinite_negative_even_rational_matches_of_nonsquare d r hd heven hr hcop hsq

/-- Every reduced rational of denominator four or eight has infinitely many
matches with odd periods. -/
theorem infinite_quarter_or_eighth_matches (d : ℕ) (z : ℤ) (hd : d = 4 ∨ d = 8)
    (hz : Odd z.natAbs) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ) * (tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  cases z with
  | ofNat r =>
    change Odd r at hz
    rcases hd with rfl | rfl
    · exact infinite_positive_quarter_matches r hz.pos
    · exact infinite_positive_eighth_matches r hz
  | negSucc r =>
    change Odd (r+1) at hz
    have h2 : (r+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by simpa only [Nat.two_dvd_ne_zero,Nat.odd_iff] using hz)).symm
    rw [show Int.negSucc r = -((r+1:ℕ):ℤ) by simp [Int.negSucc_eq]]
    rcases hd with rfl | rfl
    · exact infinite_negative_even_rational_matches 4 (r+1) (by decide) (by decide)
        (by omega) (h2.pow_right 2).symm (Or.inl (by decide))
    · exact infinite_negative_even_rational_matches 8 (r+1) (by decide) (by decide)
        (by omega) (h2.pow_right 3).symm (Or.inl (by decide))

end EvenDenominatorResidues

private theorem shiftedPowerNumerator_coprime {d c : ℕ} (hc : c.Coprime d) (k a : ℕ) :
    (d^k).Coprime ((c:ℤ)-((d^k:ℕ):ℤ)*a).natAbs := by
  have h0 : IsCoprime ((d^k:ℕ):ℤ) (c:ℤ) := (hc.symm.pow_left k).isCoprime
  have h1 : IsCoprime ((d^k:ℕ):ℤ) ((c:ℤ)-((d^k:ℕ):ℤ)*a) := by
    rw [sub_eq_add_neg, ← mul_neg]
    exact h0.add_mul_left_right _
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs] at h1
  simpa only [Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one] using h1

open Filter in
private theorem tendsto_fiber_along_shifted_powers_of_scaled_matches (d c k a : ℕ)
    (hd1 : 1 < d) (hcpos : 0 < c) (hk : 0 < k)
    (hmatches : {μ : YoungDiagram | (subdiagramCount μ).Coprime (d^k) ∧
      ((d^k:ℕ):ℤ) * (tailBase μ:ℤ) ≡ (c:ℤ)-((d^k:ℕ):ℤ)*a [ZMOD (subdiagramCount μ:ℤ)]}.Infinite) :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram |
      subdiagramCount μ = c*d^(j.factorial-k)-a}) atTop atTop := by
  let D := d^k
  let z : ℤ := (c:ℤ)-(D:ℤ)*a
  let f (j : ℕ) := c*d^(j.factorial-k)-a
  have hsize (B j : ℕ) (hj : B+a+k ≤ j) : B+a ≤ c*d^(j.factorial-k) := by
    have h0 := Nat.self_le_factorial j
    have he : B+a ≤ j.factorial-k := by omega
    have hdj := Nat.lt_pow_self (n := j.factorial-k) hd1
    have hcj : d^(j.factorial-k) ≤ c*d^(j.factorial-k) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (d^(j.factorial-k))
        (show 1 ≤ c from hcpos)
    exact (he.trans hdj.le).trans hcj
  have hGrow : Tendsto f atTop atTop := tendsto_atTop.mpr fun B => by
    filter_upwards [eventually_ge_atTop (B+a+k)] with j hj
    exact Nat.le_sub_of_add_le (hsize B j hj)
  change Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f j}) atTop atTop
  apply tendsto_fiber_of_eventual_tail_matches hmatches hGrow
  rintro μ ⟨hcop, htail⟩
  let m := subdiagramCount μ
  have hm : 0 < m := count_pos μ
  have hmd : m.Coprime d := (Nat.coprime_pow_right_iff hk m d).mp hcop
  filter_upwards [eventually_ge_atTop (a+k), eventually_ge_atTop m.totient] with j hj ht
  have hja : a ≤ c*d^(j.factorial-k) := by simpa only [zero_add] using hsize 0 j (by simpa only [zero_add] using hj)
  obtain ⟨t, ht'⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr hm) ht
  have hmod : d^j.factorial ≡ 1 [MOD m] := by
    rw [ht', pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hmd.symm).pow t
  have hjk : k ≤ j.factorial := (show k ≤ j by omega).trans (Nat.self_le_factorial j)
  have hpow : D*d^(j.factorial-k) = d^j.factorial := by
    dsimp only [D]
    rw [← pow_add, Nat.add_comm k, Nat.sub_add_cancel hjk]
  apply tailMatches_of_scaled_modEq hcop htail
  unfold f
  rw [Int.natCast_sub hja, Nat.cast_mul]
  have he : (D:ℤ)*((c:ℤ)*(d^(j.factorial-k):ℕ)-a) =
      (c:ℤ)*(d^j.factorial:ℕ)-(D:ℤ)*a := by
    rw [← hpow, Nat.cast_mul]
    ring
  rw [he]
  simpa only [Nat.cast_one,mul_one,z] using
    ((Int.natCast_modEq_iff.mpr hmod).mul_left (c:ℤ)).sub_right ((D:ℤ)*a)

open Filter in
/-- Fixed positive exponent offsets and fixed shifts preserve divergence along
factorial powers of any odd base, with any coprime positive coefficient. -/
theorem tendsto_fiber_along_shifted_odd_powers (d c k a : ℕ) (hd : Odd d) (hd1 : 1 < d)
    (hc : c.Coprime d) (hcpos : 0 < c) (hk : 0 < k) :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram |
      subdiagramCount μ = c*d^(j.factorial-k)-a}) atTop atTop :=
  tendsto_fiber_along_shifted_powers_of_scaled_matches d c k a hd1 hcpos hk
    (infinite_odd_rational_matches _ _ hd.pow (shiftedPowerNumerator_coprime hc k a))

open Filter in
/-- Factorial powers of two with exponent offset two or three, a positive odd
coefficient, and any fixed shift have growing multiplicities. -/
theorem tendsto_fiber_along_shifted_dyadic_factorial_powers (c k a : ℕ) (hc : Odd c)
    (hk : k = 2 ∨ k = 3) :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram |
      subdiagramCount μ = c*2^(j.factorial-k)-a}) atTop atTop := by
  have hkpos : 0 < k := by omega
  have hcop : c.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa only [Nat.two_dvd_ne_zero, Nat.odd_iff] using hc)).symm
  have hz := shiftedPowerNumerator_coprime hcop k a
  have h2 := hz.symm.coprime_dvd_right (dvd_pow_self 2 hkpos.ne')
  have hodd : Odd ((c:ℤ)-((2^k:ℕ):ℤ)*a).natAbs := by
    have h := Nat.prime_two.coprime_iff_not_dvd.mp h2.symm
    simpa only [Nat.two_dvd_ne_zero,Nat.odd_iff] using h
  have hd : (2:ℕ)^k = 4 ∨ (2:ℕ)^k = 8 := by rcases hk with rfl | rfl <;> decide
  exact tendsto_fiber_along_shifted_powers_of_scaled_matches 2 c k a (by decide) hc.pos hkpos
    (infinite_quarter_or_eighth_matches _ _ hd hodd)

open Filter in
/-- A sufficiently negative rational limit gives the same divergence for an
even base, as does a negative limit with denominator prime to three. -/
theorem tendsto_fiber_along_shifted_even_powers (d c k a : ℕ) (hd : Even d) (hd1 : 1 < d)
    (hc : c.Coprime d) (hcpos : 0 < c) (hk : 0 < k) (hD : 4 ≤ d^k) (ha : c < d^k*a)
    (hcover : (¬3 ∣ d^k) ∨ d^k ≤ 2*(d^k*a-c)) :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram |
      subdiagramCount μ = c*d^(j.factorial-k)-a}) atTop atTop := by
  have hz : (c:ℤ)-((d^k:ℕ):ℤ)*a = -((d^k*a-c:ℕ):ℤ) := by
    rw [Int.natCast_sub ha.le, Nat.cast_mul]
    ring
  have hcop := shiftedPowerNumerator_coprime hc k a
  rw [hz, Int.natAbs_neg, Int.natAbs_natCast] at hcop
  have heven : Even (d^k) := even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp hd).trans (dvd_pow_self d hk.ne'))
  apply tendsto_fiber_along_shifted_powers_of_scaled_matches d c k a hd1 hcpos hk
  rw [hz]
  exact infinite_negative_even_rational_matches _ _ hD heven (Nat.sub_pos_of_lt ha) hcop hcover

section NegativeUnitRationalResidues

private theorem nine_dvd_of_unit_residue_square_discriminant {d : ℕ}
    (h : IsSquare (((6*(d:ℤ)+72)^2)+12*(d:ℤ)^2)) : 9 ∣ d := by
  have h3 : 3 ∣ d := by
    by_contra hn
    exact nonsquare_of_three_dvd_l (show ¬ (3:ℤ) ∣ (d:ℤ) by exact_mod_cast hn)
      (show (3:ℤ) ∣ 6*(d:ℤ)+72 from ⟨2*(d:ℤ)+24, by ring⟩) h
  obtain ⟨s,hs⟩ := h3
  obtain ⟨v,hv⟩ := h
  have hsZ : (d:ℤ) = 3*(s:ℤ) := by exact_mod_cast hs
  have hv3 : (3:ℤ) ∣ v := by
    apply three_dvd_of_dvd_square
    refine ⟨108*((s:ℤ)+4)^2+36*(s:ℤ)^2, ?_⟩
    rw [pow_two, ← hv, hsZ]
    ring
  obtain ⟨u,hu⟩ := hv3
  have hnorm : IsSquare ((6*((s:ℤ)+4))^2+12*(s:ℤ)^2) := by
    refine ⟨u, ?_⟩
    rw [hsZ,hu] at hv
    have he : 9*((6*((s:ℤ)+4))^2+12*(s:ℤ)^2-u*u)=0 := by linear_combination hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by decide))
  have hs3 : 3 ∣ s := by
    by_contra hn
    exact nonsquare_of_three_dvd_l (show ¬ (3:ℤ) ∣ (s:ℤ) by exact_mod_cast hn)
      (show (3:ℤ) ∣ 6*((s:ℤ)+4) from ⟨2*((s:ℤ)+4),by ring⟩) hnorm
  obtain ⟨z,hz⟩ := hs3
  exact ⟨z, by rw [hs,hz]; ring⟩

private theorem not_isSquare_between_even_squares {l R : ℤ} (hl : 0 ≤ l)
    (hle : (2:ℤ)∣l) (hRe : (2:ℤ)∣R) (hlo : l^2 < R) (hhi : R < (l+2)^2) : ¬ IsSquare R := by
  rintro ⟨v,hv⟩
  have hh : |v|^2 = R := by rw [sq_abs,pow_two,← hv]
  have hlow : l < |v| := by
    by_contra! he
    have h := pow_le_pow_left₀ (abs_nonneg v) he 2
    rw [hh] at h
    omega
  have hhigh : |v| < l+2 := by
    by_contra! he
    have h := pow_le_pow_left₀ (show 0 ≤ l+2 by omega) he 2
    rw [hh] at h
    omega
  have hve : (2:ℤ)∣|v| := by
    by_contra! he
    have hmod : |v| % 2 = 1 := by omega
    have hm : |v| ≡ 1 [ZMOD 2] := by exact hmod
    have hR := (Int.modEq_zero_iff_dvd.mpr hRe)
    rw [← hh] at hR
    exact (by decide : ¬ (1:ℤ)^2 ≡ 0 [ZMOD 2]) ((hm.pow 2).symm.trans hR)
  obtain ⟨a,ha⟩ := hle
  obtain ⟨b,hb⟩ := hve
  omega

private def negativeUnitMultipleEighteenSeed (k : ℕ) (hk : 0 < k) : ThreeRowScaledCore (18*k) 1 where
  a := 2*k
  b := 1
  l := 144*(k:ℤ)^2+12*(k:ℤ)+24
  fits := by omega
  equation := by simp only [threeRowsScaledEquation]; push_cast; ring
  orbit_x_pos := by
    push_cast
    let L := 144*(k:ℤ)^2+12*(k:ℤ)+24
    have hK : 1 ≤ (k:ℤ) := by exact_mod_cast (show 1 ≤ k from hk)
    have hL : 32 ≤ L := by dsimp only [L]; nlinarith only [hK,mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega) (show 0 ≤ (k:ℤ)+1 by omega)]
    change 0 < (L^2+12*(18*(k:ℤ))^2)*3-96*L
    nlinarith only [mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ L-32 by omega), sq_pos_of_ne_zero (show (k:ℤ)≠0 by omega)]
  orbit_y_pos := by push_cast; nlinarith only [sq_nonneg (k:ℤ),show 0 ≤ (k:ℤ) by positivity]
  congruence := ⟨18*(k:ℤ)^2+6*(k:ℤ)-1,by push_cast; ring⟩

private theorem negativeUnitMultipleEighteen_nonsquare (k : ℕ) (hk : 0 < k) :
    ¬ IsSquare ((negativeUnitMultipleEighteenSeed k hk).l^2+12*((18*k:ℕ):ℤ)^2) := by
  let L := 144*(k:ℤ)^2+12*(k:ℤ)+24
  let R := L^2+12*(18*(k:ℤ))^2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hLe : (2:ℤ)∣L := ⟨72*(k:ℤ)^2+6*(k:ℤ)+12,by dsimp only [L]; ring⟩
  have hRe : (2:ℤ)∣R := by
    have hL2 : (2:ℤ)∣L^2 := by rw [pow_two]; exact hLe.mul_right L
    exact hL2.add ((by decide : (2:ℤ)∣12).mul_right _)
  have hR : ¬ IsSquare R := by
    by_cases h1 : k=1
    · apply not_isSquare_between_even_squares (l := L+10) (by omega) (hLe.add (by decide)) hRe
      · norm_num [L,R,h1]
      · norm_num [L,R,h1]
    have hkZ : 2 ≤ (k:ℤ) := by exact_mod_cast (show 2 ≤ k by omega)
    apply not_isSquare_between_even_squares (l := L+12) (by omega) (hLe.add (by decide)) hRe
    · dsimp only [L,R]
      nlinarith only [mul_nonneg (show 0 ≤ (k:ℤ)-2 by omega) (show 0 ≤ 3*(k:ℤ)+4 by omega)]
    · dsimp only [L,R]
      nlinarith only [sq_nonneg (k:ℤ),hkZ]
  simpa only [negativeUnitMultipleEighteenSeed,Nat.cast_mul,Nat.cast_ofNat, R, L] using hR

private theorem infinite_negative_unit_multiple_eighteen (k : ℕ) (hk : 0 < k) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime (18*k) ∧
      ((18*k:ℕ):ℤ) * (tailBase μ : ℤ) ≡ -1 [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  let s := negativeUnitMultipleEighteenSeed k hk
  have hpos : 0 < 18*k := Nat.mul_pos (by decide) hk
  have hK : 1 ≤ (k:ℤ) := by exact_mod_cast (show 1 ≤ k from hk)
  have hL : 6*((18*k:ℕ):ℤ) ≤ s.l := by
    dsimp only [s,negativeUnitMultipleEighteenSeed]
    push_cast
    nlinarith only [hK,mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega) (show 0 ≤ (k:ℤ) by omega)]
  apply (infinite_scaled_lifts_from_discriminant s hpos hL
    (negativeUnitMultipleEighteen_nonsquare k hk) (18*k) hpos).mono
  rintro μ ⟨hm,he⟩
  have hC : subdiagramCount (fromRows [s.a,s.b,1]) = 6*k+1 := by
    have ht := (three_rows_moments (2*k) 1 (by omega)).1
    change subdiagramCount (fromRows [2*k,1,1]) = 6*k+1
    norm_num at ht
    omega
  have hc : (6*k+1).Coprime (18*k) := by
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨1-6*(k:ℤ),2*(k:ℤ),?_⟩
    push_cast
    ring
  exact ⟨he.gcd_eq.symm.trans (by rwa [hC]),hm⟩

/-- Every negative unit fraction has infinitely many matching tails whose periods
are coprime to its denominator. -/
theorem infinite_negative_unit_rational_matches (d : ℕ) (hd : 0 < d) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ) * (tailBase μ : ℤ) ≡ -1 [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  by_cases hodd : Odd d
  · simpa only [Nat.cast_one] using infinite_negative_odd_rational_matches d 1 hodd (by decide) (by simp)
  have hev : Even d := Nat.not_odd_iff_even.mp hodd
  by_cases h2 : d=2
  · subst d
    simpa only [Nat.cast_ofNat, Nat.cast_one] using infinite_negative_half_residue_matches 1 (by decide)
  obtain ⟨u,hu⟩ := even_iff_two_dvd.mp hev
  have hd4 : 4 ≤ d := by omega
  let s := negativeEvenDenominatorSeed d 1 hd4 hev (by decide)
  have hL : s.l = 6*(d:ℤ)+72 := by dsimp only [s,negativeEvenDenominatorSeed]; push_cast; ring
  by_cases hD : IsSquare (s.l^2+12*(d:ℤ)^2)
  · have h9 := nine_dvd_of_unit_residue_square_discriminant (hL ▸ hD)
    have h18 : 18 ∣ d := (by decide : Nat.Coprime 2 9).mul_dvd_of_dvd_of_dvd ⟨u,hu⟩ h9
    obtain ⟨k,rfl⟩ := h18
    exact infinite_negative_unit_multiple_eighteen k (by omega)
  have hL' : 6*(d:ℤ)≤s.l := by rw [hL]; omega
  apply (infinite_scaled_lifts_from_discriminant s hd hL' hD d hd).mono
  rintro μ ⟨hm,hCong⟩
  have hC : subdiagramCount (fromRows [s.a,s.b,1]) = 1 := by
    change subdiagramCount (fromRows [0,0,1]) = 1
    rw [subdiagramCount_fromRows]
    decide
  exact ⟨hCong.gcd_eq.symm.trans (by simp [hC]), hm⟩

end NegativeUnitRationalResidues

/-- The signed row-count polynomial specifies which congruence class the periods
of a lifted family occupy. -/
private theorem infinite_scaled_lifts_from_signed_period (d P : ℕ) (hd : 0 < d) (hP : 0 < P)
    (R l a₀ b₀ : ℤ) (hl : 2*(d:ℤ) < l)
    (hsq : ¬ IsSquare (l^2+12*(d:ℤ)^2))
    (hs : threeRowsScaledEquation d R l a₀ b₀)
    (hz : 0 < 6*(d:ℤ)*(4*(a₀+1)-(2*b₀+1))+96*R-l*(2*b₀+1))
    (hc24 : (24:ℤ) ∣ (l+6*(d:ℤ))*(2*b₀+1)-96*R-12*(d:ℤ)) :
    {μ : YoungDiagram | (d:ℤ)*(tailBase μ:ℤ) ≡ -R [ZMOD (subdiagramCount μ:ℤ)] ∧
      ((a₀+1)*(2*b₀+1)-b₀*(b₀+1)) ≡ (subdiagramCount μ:ℤ) [ZMOD (P:ℤ)]}.Infinite := by
  let D : ℤ := d
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast hd
  let Δ := l^2+12*D^2
  let q := 2*b₀+1
  let x := 4*(a₀+1)-q
  let u := Δ*q-96*R*l
  let v := 6*D*x+96*R-l*q
  have hbranch : u^2 < Δ*v^2 := by
    have hnorm : u^2-Δ*v^2 = -12*D*(D*(96*R)^2+Δ*(l+2*D)) := by
      change x*(3*D*x+96*R-l*q)=D*q^2+l+2*D at hs
      dsimp only [u,v,Δ]
      linear_combination -12*D*(l^2+12*D^2)*hs
    have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
    have hlD : 0 < l+2*D := by linarith only [hl,hD]
    have hp : 0 < 12*D*(D*(96*R)^2+Δ*(l+2*D)) := by positivity
    linarith only [hnorm,hp]
  let T : Set YoungDiagram := {μ | (d:ℤ)*(tailBase μ:ℤ) ≡ -R [ZMOD (subdiagramCount μ:ℤ)] ∧
      ((a₀+1)*(2*b₀+1)-b₀*(b₀+1)) ≡ (subdiagramCount μ:ℤ) [ZMOD (P:ℤ)]}
  intro hf
  obtain ⟨B,hB⟩ := (hf.image fun μ => μ.rowLen 0).bddAbove
  obtain ⟨a,b,hba,hfits,ha,hb,he⟩ := lift_threeRowsScaledEquation_from_signed_seed d hd R l hl
    hsq a₀ b₀ hs hz (Or.inr hbranch) (24*P) (by positivity) (B+1)
  have hb24 : b₀ ≡ (b:ℤ) [ZMOD 24] := hb.of_dvd (by exact_mod_cast (dvd_mul_right 24 P))
  have hh := ((((hb24.mul_left 2).add_right 1).mul_left (l+6*D)).sub_right (96*R)).sub_right (12*D)
  have hC24 : (24:ℤ) ∣ (l+6*D)*(2*(b:ℤ)+1)-96*R-12*D :=
    Int.modEq_zero_iff_dvd.mp (hh.symm.trans (Int.modEq_zero_iff_dvd.mpr hc24))
  let μ := fromRows [a,b,1]
  let c := subdiagramCount μ
  have hc : (c:ℤ) = ((a:ℤ)+1)*(2*(b:ℤ)+1)-(b:ℤ)*((b:ℤ)+1) := by
    have hh : (c:ℤ)+(b:ℤ)*((b:ℤ)+1) = ((a:ℤ)+1)*(2*(b:ℤ)+1) := by
      dsimp only [c,μ]
      exact_mod_cast (three_rows_moments a b hfits).1
    linarith only [hh]
  have hap : a₀ ≡ (a:ℤ) [ZMOD (P:ℤ)] := ha.of_dvd (by exact_mod_cast (dvd_mul_left P 24))
  have hbp : b₀ ≡ (b:ℤ) [ZMOD (P:ℤ)] := hb.of_dvd (by exact_mod_cast (dvd_mul_left P 24))
  have hmod := ((hap.add_right 1).mul ((hbp.mul_left 2).add_right 1)).sub (hbp.mul (hbp.add_right 1))
  have hμ : μ ∈ T := ⟨tailBase_scaled_modEq μ (three_rows_scaled_moment_of_lift_equation D R hfits l he hC24),
    hc.symm ▸ hmod⟩
  have hw := hB (Set.mem_image_of_mem (fun μ => μ.rowLen 0) hμ)
  change μ.rowLen 0 ≤ B at hw
  rw [show μ.rowLen 0 = a from rowLen_fromRows_cons _ _] at hw
  omega

section SignedPositiveRationalResidues

/-- A starting period of `-m` in the row-count polynomial gives a positive
rational residue after lifting from two signed widths. Here the numerator is `m*s`. -/
private theorem infinite_positive_rational_matches_from_signed_seed_period (d m s P : ℕ)
    (hd : 0 < d) (hm : 0 < m) (hs : 0 < s) (hP : 0 < P)
    (hcong : 6 ∣ d * (m+1) * (4*m+5))
    (hnonsquare : let l : ℤ := (4*(m:ℤ)+2)*d+24*(s:ℤ)
      ¬ IsSquare (l^2+12*(d:ℤ)^2)) :
    {μ : YoungDiagram | -(m:ℤ) ≡ (subdiagramCount μ:ℤ) [ZMOD (P:ℤ)] ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ ((m*s:ℕ):ℤ) [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  let D : ℤ := d
  let M : ℤ := m
  let S : ℤ := s
  let R := -(M*S)
  let l := (4*M+2)*D+24*S
  let a₀ := -M-1
  let b₀ := -2*M-1
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast hd
  have hM : 1 ≤ M := by dsimp only [M]; exact_mod_cast (show 1 ≤ m from hm)
  have hS : 0 < S := by dsimp only [S]; exact_mod_cast hs
  have hl : 2*D < l := by
    have h1 : 0 < 4*M*D := by positivity
    dsimp only [l]
    nlinarith only [h1,hS]
  let q₀ := 2*b₀+1
  let x₀ := 4*(a₀+1)-q₀
  have hx₀ : x₀ = 1 := by dsimp only [x₀,q₀,a₀,b₀]; ring
  have hq₀ : q₀ = -4*M-1 := by dsimp only [q₀,b₀]; ring
  have hseed : threeRowsScaledEquation d R l a₀ b₀ := by
    change x₀*(3*D*x₀+96*R-l*q₀) = D*q₀^2+l+2*D
    rw [hx₀,hq₀]
    dsimp only [R,l]
    ring
  let z₀ := 6*D*x₀+96*R-l*q₀
  have hz : 0 < z₀ := by
    have he : z₀ = (4*M+2)*D*(4*M+1)+24*S+6*D := by
      dsimp only [z₀]
      rw [hx₀,hq₀]
      dsimp only [R,l]
      ring
    rw [he]
    have hMp : 0 < M := by omega
    positivity
  have hsmod : (24:ℤ) ∣ (l+6*D)*q₀-96*R-12*D := by
    have he : (l+6*D)*q₀-96*R-12*D = -4*(D*(M+1)*(4*M+5))-24*S := by
      rw [hq₀]
      dsimp only [l,R]
      ring
    rw [he]
    have hh : (6:ℤ) ∣ D*(M+1)*(4*M+5) := by dsimp only [D,M]; exact_mod_cast hcong
    exact ((mul_dvd_mul (dvd_refl (4:ℤ)) hh).neg_right).sub (dvd_mul_right 24 S)
  apply (infinite_scaled_lifts_from_signed_period d P hd hP R l a₀ b₀ hl hnonsquare hseed hz hsmod).mono
  rintro μ ⟨hR,hC⟩
  have hCount : (a₀+1)*(2*b₀+1)-b₀*(b₀+1) = -M := by dsimp only [a₀,b₀]; ring
  rw [hCount] at hC
  exact ⟨hC,by simpa only [R,D,M,S,Nat.cast_mul,neg_neg] using hR⟩

/-- A signed period of minus a divisor of the numerator produces infinitely many
matches with periods coprime to the denominator. -/
theorem infinite_positive_rational_matches_from_signed_seed (d m s : ℕ)
    (hd : 0 < d) (hm : 0 < m) (hs : 0 < s) (hcop : d.Coprime m)
    (hcong : 6 ∣ d * (m+1) * (4*m+5))
    (hnonsquare : let l : ℤ := (4*(m:ℤ)+2)*d+24*(s:ℤ)
      ¬ IsSquare (l^2+12*(d:ℤ)^2)) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ ((m*s:ℕ):ℤ) [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  apply (infinite_positive_rational_matches_from_signed_seed_period d m s d hd hm hs hd hcong hnonsquare).mono
  rintro μ ⟨hC,hR⟩
  obtain ⟨j,hj⟩ := hC.dvd
  have hce : (subdiagramCount μ:ℤ) = -(m:ℤ)+(d:ℤ)*j := by linarith only [hj]
  have hcopZ : IsCoprime (d:ℤ) (subdiagramCount μ:ℤ) := by
    rw [hce]
    exact hcop.isCoprime.neg_right.add_mul_left_right j
  exact ⟨hcopZ.natCoprime.symm,hR⟩

/-- Positive rational numbers with denominator prime to three have infinitely
many matching tails with coprime periods, including arbitrary even denominators. -/
theorem infinite_positive_rational_matches_prime_to_three (d r : ℕ) (hd : 0 < d)
    (hr : 0 < r) (hp : ¬3 ∣ d) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ (r:ℤ) [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  have hc : 6 ∣ d*(1+1)*(4*1+5) := ⟨3*d,by ring⟩
  have h := infinite_positive_rational_matches_from_signed_seed d 1 r hd (by decide) hr (by simp) hc (by
    dsimp
    apply nonsquare_of_three_dvd_l (show ¬ (3:ℤ) ∣ (d:ℤ) by exact_mod_cast hp)
    exact ⟨2*(d:ℤ)+8*(r:ℤ),by ring⟩)
  simpa only [one_mul] using h

/-- The signed seed with period minus the numerator works uniformly for positive
fractions at least three quarters. -/
theorem infinite_positive_rational_matches_of_large_numerator (d r : ℕ) (hd : 0 < d)
    (hcop : d.Coprime r) (hsize : 3*d ≤ 4*r) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ (r:ℤ) [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  have hr : 0 < r := by omega
  by_cases h3 : 3 ∣ d
  · by_cases hdodd : Odd d
    · exact (infinite_odd_rational_matches d (r:ℤ) hdodd (by simpa only [Int.natAbs_natCast] using hcop))
    have h6 : 6 ∣ d := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hdodd)) h3
    have hc : 6 ∣ d*(r+1)*(4*r+5) := (h6.mul_right _).mul_right _
    have h := infinite_positive_rational_matches_from_signed_seed d r 1 hd hr (by decide) hcop hc (by
      let L : ℤ := (4*(r:ℤ)+2)*d+24
      let Δ := L^2+12*(d:ℤ)^2
      change ¬ IsSquare Δ
      have hdZ : 0 < (d:ℤ) := by exact_mod_cast hd
      have hrZ : 0 < (r:ℤ) := by exact_mod_cast hr
      have hsZ : 3*(d:ℤ) ≤ 4*(r:ℤ) := by exact_mod_cast hsize
      have hl₀ : 0 ≤ L := by dsimp only [L]; positivity
      have hl : 3*(d:ℤ)^2 ≤ L := by
        dsimp only [L]
        nlinarith only [mul_le_mul_of_nonneg_right hsZ hdZ.le,hdZ]
      have hLe : (2:ℤ)∣L := ⟨(2*(r:ℤ)+1)*d+12,by dsimp only [L]; ring⟩
      have hDe : (2:ℤ)∣Δ := by
        exact (show (2:ℤ)∣L^2 by rw [pow_two]; exact hLe.mul_right L).add
          ((by decide : (2:ℤ)∣12).mul_right _)
      apply not_isSquare_between_even_squares hl₀ hLe hDe
      · dsimp only [Δ]
        nlinarith only [sq_pos_of_pos hdZ]
      · dsimp only [Δ]
        nlinarith only [hl])
    simpa only [mul_one] using h
  · exact infinite_positive_rational_matches_prime_to_three d r hd hr h3

end SignedPositiveRationalResidues


section NormalizedRationalResidues

private def normalizedSeedConstant (D T r B : ℤ) : ℤ :=
  (D^2-T^2)*(D^2+3*T^2)-12*B*r*T^3

private def normalizedSeedOffset (D T B K : ℤ) : ℤ :=
  D*((D+B*K)^2+(D+B*K)*D+D^2+2*T^2)

/-- The factorization of the signed starting equation produces integral widths
once the seed constant and the second-row parameter have the indicated divisibilities. -/
private theorem normalized_rational_widths (D T r B J : ℤ)
    (hD : 3 ≤ D) (hT : D < T) (hJ : 0 < J)
    (hbound : 6*T^2*J ≤ -normalizedSeedConstant D T r B) (hrel : D^3 = 3*T+J)
    (hc : IsCoprime T J) (hD3 : (3:ℤ) ∣ D) (hJ3 : (3:ℤ) ∣ J)
    (hdiv : B*J ∣ -normalizedSeedConstant D T r B) :
    ∃ Q X L K : ℤ,
      6*T ≤ Q ∧ Q+2 ≤ X ∧ 6*D^2 ≤ L ∧
      B*K*J = -normalizedSeedConstant D T r B ∧
      Q*T = D+B*K ∧ L = 3*T*X-D*(Q^2+2) ∧
      D*Q*(Q^2+2)-12*B*r-3*T = 3*B*K*X ∧
      3*T^3*X = normalizedSeedOffset D T B K-J := by
  obtain ⟨K,hk⟩ := hdiv
  let F := normalizedSeedConstant D T r B
  let A := normalizedSeedOffset D T B K
  have hK : B*K*J = -F := by dsimp only [F]; linear_combination -hk
  have hTp : 0 < T := by omega
  have hBK : 6*T^2 ≤ B*K := by
    apply le_of_mul_le_mul_right _ hJ
    rwa [hK]
  have hBKp : 0 < B*K := by nlinarith only [hBK,sq_pos_of_pos hTp]
  have hcD : IsCoprime T D := by
    apply (IsCoprime.pow_right_iff (by decide : 0 < 3)).mp
    rw [hrel,show 3*T+J = J+T*3 by ring]
    exact hc.add_mul_left_right 3
  have hcBK : IsCoprime T (B*K) := by
    have he : -F = -(D^4)+T*(T*(-2*D^2+3*T^2+12*B*r*T)) := by
      dsimp only [F,normalizedSeedConstant]
      ring
    have hcf : IsCoprime T (-F) := by
      rw [he]
      exact (hcD.pow_right (n := 4)).neg_right.add_mul_left_right _
    exact hcf.of_isCoprime_of_dvd_right ⟨J,hK.symm⟩
  have htd : T ∣ D+B*K := by
    apply hc.dvd_of_dvd_mul_right
    refine ⟨T*(-2*D^2+3*T^2+12*B*r*T)-3*D,?_⟩
    dsimp only [F,normalizedSeedConstant] at hK
    linear_combination hK - D*hrel
  obtain ⟨Q,hQ⟩ := htd
  have hQT : Q*T = D+B*K := by linarith only [hQ]
  have hQ6 : 6*T ≤ Q := by
    apply le_of_mul_le_mul_right _ hTp
    nlinarith only [hQT,hBK,hD]
  let U := D*Q*(Q^2+2)-12*B*r-3*T
  have hU : T^3*U = B*K*(A-J) := by
    have he : T^3*U = D*(Q*T)*((Q*T)^2+2*T^2)-12*B*r*T^3-3*T^4 := by
      dsimp only [U]
      ring
    rw [he,hQT]
    dsimp only [A,normalizedSeedOffset]
    dsimp only [F,normalizedSeedConstant] at hK
    linear_combination hK
  have hA : (3:ℤ) ∣ A-J :=
    (hD3.mul_right _).sub hJ3
  have hcp : IsCoprime (T^3) (3*(B*K)) := (hc.of_isCoprime_of_dvd_right hJ3).mul_right hcBK |>.pow_left
  have hdivU : 3*(B*K) ∣ U := by
    apply hcp.symm.dvd_of_dvd_mul_left
    rw [hU,mul_comm 3 (B*K)]
    exact mul_dvd_mul dvd_rfl hA
  obtain ⟨X,hX⟩ := hdivU
  have hXA : 3*T^3*X = A-J := by
    have h0 : (B*K)*(3*T^3*X-(A-J))=0 := by linear_combination hU-T^3*hX
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hBKp.ne')
  let L := 3*T*X-D*(Q^2+2)
  have hL : 6*D^2 ≤ L := by
    have he : T^2*L = D^2*(Q*T+D)-J := by
      have h0 : T^2*L = 3*T^3*X-D*((Q*T)^2+2*T^2) := by dsimp only [L]; ring
      rw [h0,hXA,hQT]
      dsimp only [A,normalizedSeedOffset]
      ring
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hTp)
    have h1 : 6*T^2 ≤ Q*T := by nlinarith only [mul_le_mul_of_nonneg_right hQ6 hTp.le]
    nlinarith only [he,hrel,hTp,mul_le_mul_of_nonneg_right h1 (sq_nonneg D)]
  have hfit : Q+2 ≤ X := by
    have hQ2 : 2 ≤ Q := by omega
    have hh1 : 3*T*(Q+2) ≤ Q^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hQ6 (show 0 ≤ Q by omega),
        mul_nonneg (show 0 ≤ Q-2 by omega) hTp.le]
    have hh2 : Q^2 ≤ D*(Q^2+2) := by
      nlinarith only [mul_nonneg (show 0 ≤ D-1 by omega) (sq_nonneg Q),hD]
    have hh3 : D*(Q^2+2) ≤ 3*T*X := by
      dsimp only [L] at hL
      nlinarith only [hL,sq_nonneg D]
    exact le_of_mul_le_mul_left (hh1.trans (hh2.trans hh3)) (by positivity)
  exact ⟨Q,X,L,K,hQ6,hfit,hL,hK,hQT,rfl,by simpa only [U,mul_assoc] using hX,hXA⟩

private theorem normalized_q_odd_of_zmod (Q : ℤ) (hQ : 4*(Q:ZMod 8) = 4) :
    Q % 2 = 1 := by
  have h : 4*Q ≡ 4 [ZMOD 8] := (ZMod.intCast_eq_intCast_iff _ _ 8).mp (by
    push_cast
    exact hQ)
  have he := h.dvd
  omega

private theorem normalized_odd_t_reduction {d t b k j q x : ZMod 8}
    (ht : t^2=1) (hq : q*t=d+b*k)
    (hx : 3*t^3*x=d*((d+b*k)^2+(d+b*k)*d+d^2+2*t^2)-j) :
    q=t*(d+b*k) ∧ x+q=(3*t^3)*(d*((d+b*k)^2+(d+b*k)*d+d^2+2*t^2)-j+3*t^2*(d+b*k)) := by
  constructor
  · linear_combination t*hq-q*ht
  · have hg : (3*t^3)*(x+q) =
        d*((d+b*k)^2+(d+b*k)*d+d^2+2*t^2)-j+3*t^2*(d+b*k) := by
      linear_combination hx + 3*t^2*hq
    rw [← hg,← mul_assoc]
    have h : (3*t^3)*(3*t^3)=1 := by
      linear_combination 9*(t^4+t^2+1)*ht + (by decide : (9:ZMod 8)=1)
    rw [h,one_mul]

set_option maxRecDepth 2048 in
private theorem normalized_odd_dt_certificate : ∀ (d t k : ZMod 8),
    d^2=1 → t^2=1 →
    (∀ b : ZMod 8, b=2 ∨ b=4 →
      4*(t*(d+b*k))=4 ∧
      (3*t^3)*(d*((d+b*k)^2+(d+b*k)*d+d^2+2*t^2)-12+3*t^2*(d+b*k))=4) := by
  decide

private theorem normalized_odd_dt_congruences (D T B K Q X : ℤ)
    (hB : B=2 ∨ B=4) (hD : D^2 ≡ 1 [ZMOD 8]) (hT : T^2 ≡ 1 [ZMOD 8])
    (hQT : Q*T=D+B*K) (hXA : 3*T^3*X=normalizedSeedOffset D T B K-12) :
    Q%2=1 ∧ X+Q ≡ 4 [ZMOD 8] ∧ D*(X+2*Q-4) ≡ T [ZMOD B] := by
  have hd : (D:ZMod 8)^2 = 1 := by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hD
  have ht : (T:ZMod 8)^2 = 1 := by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hT
  have hq := congrArg (fun z : ℤ => (z : ZMod 8)) hQT
  have hx := congrArg (fun z : ℤ => (z : ZMod 8)) hXA
  simp only [normalizedSeedOffset,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hq hx
  have hb : (B:ZMod 8)=2 ∨ (B:ZMod 8)=4 := hB.imp (by rintro rfl; rfl) (by rintro rfl; rfl)
  obtain ⟨hq',hx'⟩ := normalized_odd_t_reduction ht hq hx
  obtain ⟨hq'',hx''⟩ := normalized_odd_dt_certificate (D:ZMod 8) (T:ZMod 8) K hd ht B hb
  have hXQ : X+Q ≡ 4 [ZMOD 8] := (ZMod.intCast_eq_intCast_iff _ _ 8).mp (by
    push_cast
    rw [hx', hx''])
  have hB8 : B ∣ 8 := by rcases hB with rfl | rfl <;> decide
  have hdB := hD.of_dvd hB8
  have htB := hT.of_dvd hB8
  have hqtB : Q*T ≡ D [ZMOD B] := Int.modEq_iff_dvd.mpr ⟨-K,by linarith only [hQT]⟩
  have hqB : Q ≡ D*T [ZMOD B] := by
    have h := htB.mul_left Q
    rw [pow_two,← mul_assoc,mul_one] at h
    exact h.symm.trans (hqtB.mul_right T)
  have hdqB : D*Q ≡ T [ZMOD B] := by
    refine (hqB.mul_left D).trans ?_
    simpa only [← mul_assoc,← pow_two,one_mul] using hdB.mul_right T
  have hsum : X+2*Q-4 ≡ Q [ZMOD B] := by
    convert (hXQ.of_dvd hB8).add_right (Q-4) using 1 <;> ring
  exact ⟨normalized_q_odd_of_zmod Q (by rw [hq',hq'']),hXQ,(hsum.mul_left D).trans hdqB⟩

set_option maxRecDepth 2048 in
private theorem normalized_even_d_certificate : ∀ (d t r : ZMod 8),
    4*d=0 → t^2=1 → r^2=1 →
    let k := -3*((d^2-t^2)*(d^2+3*t^2)-12*r*t^3)
    4*(t*(d+k))=4 ∧
      (3*t^3)*(d*((d+k)^2+(d+k)*d+d^2+2*t^2)-3+3*t^2*(d+k))=4 := by
  decide

private theorem normalized_even_d_congruences (D T r K Q X : ℤ)
    (hD : Even D) (hT : T^2 ≡ 1 [ZMOD 8]) (hr : r^2 ≡ 1 [ZMOD 8])
    (hK : 1*K*3 = -normalizedSeedConstant D T r 1)
    (hQT : Q*T=D+1*K) (hXA : 3*T^3*X=normalizedSeedOffset D T 1 K-3) :
    Q%2=1 ∧ X+Q ≡ 4 [ZMOD 8] := by
  have hd : 4*(D:ZMod 8)=0 := by
    have hmod : 4*D ≡ 0 [ZMOD 8] := Int.modEq_zero_iff_dvd.mpr (by
      obtain ⟨v,hv⟩ := hD
      exact ⟨v,by rw [hv]; ring⟩)
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hmod
  have ht : (T:ZMod 8)^2 = 1 := by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hT
  have hrr : (r:ZMod 8)^2 = 1 := by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hr
  have hk := congrArg (fun z : ℤ => (z : ZMod 8)) hK
  have hq := congrArg (fun z : ℤ => (z : ZMod 8)) hQT
  have hx := congrArg (fun z : ℤ => (z : ZMod 8)) hXA
  simp only [normalizedSeedConstant,normalizedSeedOffset,Int.cast_mul,Int.cast_add,Int.cast_sub,
    Int.cast_neg,Int.cast_pow,Int.cast_ofNat,Int.cast_one,one_mul] at hk hq hx
  have hk' : (K:ZMod 8) = -3*(((D:ZMod 8)^2-(T:ZMod 8)^2)*((D:ZMod 8)^2+3*(T:ZMod 8)^2)-
      12*(r:ZMod 8)*(T:ZMod 8)^3) := by
    linear_combination 3*hk - (K:ZMod 8)*(by decide : (9:ZMod 8)=1)
  obtain ⟨hq',hx'⟩ := normalized_odd_t_reduction (b := 1) ht
    (by simpa only [one_mul] using hq) (by simpa only [one_mul] using hx)
  simp only [one_mul,hk'] at hq' hx'
  obtain ⟨hq'',hx''⟩ := normalized_even_d_certificate (D:ZMod 8) (T:ZMod 8) r hd ht hrr
  exact ⟨normalized_q_odd_of_zmod Q (by rw [hq',hq'']), (ZMod.intCast_eq_intCast_iff _ _ 8).mp (by
    push_cast
    rw [hx',hx''])⟩

set_option maxRecDepth 2048 in
private theorem normalized_even_t_certificate : ∀ (d t r : ZMod 8),
    d^2=1 → 4*t=0 → r^2=1 → d^3=3*(t+1) →
    let u := 3*(-2*d^2+3*t^2+12*r*t)
    (9-6*d+3*d^2*t+12*r*d^2-6*d^2*u+3*d*t*u^2)+(-d+t*u)=4 := by
  decide

private theorem normalized_even_t_congruences (D T r K Q X : ℤ)
    (hTpos : 0 < T) (hD : D^2 ≡ 1 [ZMOD 8]) (hT : Even T) (hr : r^2 ≡ 1 [ZMOD 8])
    (hD3 : (3:ℤ) ∣ D) (hrel : D^3=3*T+3)
    (hK : 1*K*3 = -normalizedSeedConstant D T r 1)
    (hQT : Q*T=D+1*K) (hXA : 3*T^3*X=normalizedSeedOffset D T 1 K-3) :
    Q%2=1 ∧ X+Q ≡ 4 [ZMOD 8] := by
  obtain ⟨v,hv⟩ := hD3
  let U := -6*v^2+T^2+4*r*T
  have hU : 3*U = -2*D^2+3*T^2+12*r*T := by dsimp only [U]; rw [hv]; ring
  have hq : Q=-D+T*U := by
    dsimp only [normalizedSeedConstant] at hK
    have he : 3*T*(Q-(-D+T*U))=0 := by
      linear_combination hK+3*hQT-D*hrel-T^2*hU
    rcases mul_eq_zero.mp he with h | h
    · exact ((show 0 < 3*T by positivity).ne' h).elim
    · linarith only [h]
  have hx : 9*X = 9-6*D+3*D^2*T+12*r*D^2-6*D^2*U+3*D*T*U^2 := by
    have h0 : T^3*(9*X-(9-6*D+3*D^2*T+12*r*D^2-6*D^2*U+3*D*T*U^2))=0 := by
      rw [normalizedSeedOffset,← hQT,hq] at hXA
      linear_combination 3*hXA +
        (3*(T^2-T+1)-2*D*T^2)*hrel+D^2*T^2*hU
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hTpos.ne'))
  have hd : (D:ZMod 8)^2 = 1 := by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hD
  have ht : 4*(T:ZMod 8)=0 := by
    have hmod : 4*T ≡ 0 [ZMOD 8] := Int.modEq_zero_iff_dvd.mpr (by
      obtain ⟨w,hw⟩ := hT
      exact ⟨w,by rw [hw]; ring⟩)
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hmod
  have hrr : (r:ZMod 8)^2 = 1 := by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hr
  have hadd := congrArg (fun z : ℤ => (z : ZMod 8)) hrel
  have hu := congrArg (fun z : ℤ => (z : ZMod 8)) hU
  have hq8 := congrArg (fun z : ℤ => (z : ZMod 8)) hq
  have hx8 := congrArg (fun z : ℤ => (z : ZMod 8)) hx
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_pow,Int.cast_ofNat] at hadd hu hq8 hx8
  have hrel' : (D:ZMod 8)^3=3*((T:ZMod 8)+1) := by rw [hadd]; ring
  have hu' : (U:ZMod 8)=3*(-2*(D:ZMod 8)^2+3*(T:ZMod 8)^2+12*(r:ZMod 8)*(T:ZMod 8)) := by
    linear_combination 3*hu - (U:ZMod 8)*(by decide : (9:ZMod 8)=1)
  have hs := normalized_even_t_certificate (D:ZMod 8) (T:ZMod 8) (r:ZMod 8) hd ht hrr hrel'
  have h4 : 4*(D:ZMod 8)=4 := (by decide : ∀ d : ZMod 8, d^2=1 → 4*d=4) _ hd
  refine ⟨normalized_q_odd_of_zmod Q (by rw [hq8]; linear_combination -h4+(U:ZMod 8)*ht+
    (by decide : (-4:ZMod 8)=4)), (ZMod.intCast_eq_intCast_iff _ _ 8).mp ?_⟩
  push_cast
  rw [show (9:ZMod 8)=1 by decide,one_mul] at hx8
  rw [hx8,hq8,hu']
  exact hs

private theorem normalized_denominator_factorization (d : ℕ) (hd : Even d) :
    ∃ e D B : ℕ, d=e*D ∧ e*B=8 ∧ (B=1 ∨ (B=2 ∨ B=4) ∧ Odd D) := by
  by_cases h8 : 8 ∣ d
  · obtain ⟨D,hD⟩ := h8
    exact ⟨8,D,1,hD,by decide,Or.inl rfl⟩
  by_cases h4 : 4 ∣ d
  · obtain ⟨D,hD⟩ := h4
    have hO : Odd D := Nat.odd_iff.mpr (by
      by_contra! hn
      have he : 2 ∣ D := by omega
      obtain ⟨k,hk⟩ := he
      apply h8
      exact ⟨k,by omega⟩)
    exact ⟨4,D,2,hD,by decide,Or.inr ⟨Or.inl rfl,hO⟩⟩
  · obtain ⟨D,hD⟩ := even_iff_two_dvd.mp hd
    have hO : Odd D := Nat.odd_iff.mpr (by
      by_contra! hn
      have he : 2 ∣ D := by omega
      obtain ⟨k,hk⟩ := he
      apply h4
      exact ⟨k,by omega⟩)
    exact ⟨2,D,4,hD,by decide,Or.inr ⟨Or.inr rfl,hO⟩⟩

private theorem normalized_odd_square {z : ℤ} (ho : Odd z) :
    z^2 ≡ 1 [ZMOD 8] := by
  obtain ⟨w,hw⟩ := odd_iff_exists_bit1.mp ho
  obtain ⟨v,hv⟩ := even_iff_two_dvd.mp (Int.even_mul_succ_self w)
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-v,by rw [hw]; linear_combination -4*hv⟩

private theorem normalized_odd_product {D T : ℤ} (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hDo : Odd D) (hTo : Odd T) :
    (32:ℤ) ∣ (D^2-T^2)*(D^2+3*T^2) := by
  have hd := Int.toNat_of_nonneg hD
  have ht := Int.toNat_of_nonneg hT
  rw [← hd] at hDo ⊢
  rw [← ht] at hTo ⊢
  exact odd_square_product_dvd32 (by exact_mod_cast hDo) (by exact_mod_cast hTo)

private theorem normalized_rational_coordinates (D r B : ℤ) (hD : 3 ≤ D)
    (hr : 1 ≤ r ∨ (9 ≤ D ∧ -r*B ≤ 4*D)) (hD3 : (3:ℤ) ∣ D) (hrO : Odd r) (hcases : B=1 ∨ (B=2 ∨ B=4) ∧ Odd D) :
    ∃ Q X L K T : ℤ, D<T ∧ 6*T≤Q ∧ Q+2≤X ∧ 6*D^2≤L ∧
      Q%2=1 ∧ X+Q ≡ 4 [ZMOD 8] ∧ D*(X+2*Q-4) ≡ T [ZMOD B] ∧
      Q*T=D+B*K ∧ L=3*T*X-D*(Q^2+2) ∧ D*Q*(Q^2+2)-12*B*r-3*T=3*B*K*X := by
  obtain ⟨u,hu⟩ := hD3
  let j : ℤ := if B=1 then 1 else 4
  let J : ℤ := 3*j
  let T : ℤ := 9*u^3-j
  have hj : j=1 ∨ j=4 := by dsimp only [j]; split <;> simp
  have hup : 1 ≤ u := by omega
  have hU3 : u ≤ u^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ u*(u+1) by positivity)]
  have hDltT : D < T := by dsimp only [T]; rcases hj with hj | hj <;> omega
  have hTp : 0 < T := by omega
  have hrel : D^3=3*T+J := by dsimp only [T,J]; rw [hu]; ring
  have hB : 0 < B := by rcases hcases with h | ⟨h | h,_⟩ <;> omega
  have hJ : 0 < J := by dsimp only [J]; rcases hj with h | h <;> omega
  have hsmallJ : 6*J ≤ 12*B*T := by
    have hT5 : 5 ≤ T := by dsimp only [T]; rcases hj with h | h <;> omega
    have hJ12 : J ≤ 12 := by dsimp only [J]; rcases hj with h | h <;> omega
    rcases hcases with rfl | ⟨rfl | rfl,_⟩
    · have hJ3 : J=3 := by simp [J,j]
      omega
    · omega
    · omega
  have hj3 : (3:ℤ) ∣ J := dvd_mul_right _ _
  have hT3 : ¬ (3:ℤ) ∣ T := by
    have hmod : T % 3 = 2 := by
      have hm : (9*u^3) % 3 = 0 := Int.emod_eq_zero_of_dvd ⟨3*u^3,by ring⟩
      dsimp only [T]
      rcases hj with h | h <;> rw [h,Int.sub_emod,hm] <;> decide
    omega
  have hUodd : Odd u ↔ Odd D := by rw [hu,Int.odd_mul]; exact ⟨fun h => ⟨by decide,h⟩,And.right⟩
  have hT_odd : B≠1 → Odd D → Odd T := by
    intro hb hDo
    have he : j=4 := by simp [j,hb]
    dsimp only [T]
    rw [he]
    exact ((by decide : Odd (9:ℤ)).mul ((hUodd.mpr hDo).pow)).sub_even (by decide)
  have hF3 : (3:ℤ) ∣ -normalizedSeedConstant D T r B := by
    have h1 : (3:ℤ) ∣ D^2+3*T^2 := ⟨3*u^2+T^2,by rw [hu]; ring⟩
    have h2 : (3:ℤ) ∣ 12*B*r*T^3 :=
      (((by decide : (3:ℤ) ∣ 12).mul_right B).mul_right r).mul_right _
    unfold normalizedSeedConstant
    rw [neg_sub]
    exact h2.sub (h1.mul_left _)
  have hc : IsCoprime T J := by
    have hc3 := (three_isCoprime_of_not_dvd hT3).symm
    rcases hcases with hb | ⟨hb,hDo⟩
    · simpa [J,j,hb] using hc3
    · have hb1 : B≠1 := by rcases hb with h | h <;> omega
      have hTo := hT_odd hb1 hDo
      have hT4 := odd_isCoprime_four (t := T.toNat) (by exact_mod_cast (Int.toNat_of_nonneg hTp.le).symm ▸ hTo)
      rw [Int.toNat_of_nonneg hTp.le] at hT4
      have hh := hc3.mul_right hT4
      simpa [J,j,hb1] using hh
  have hdiv : B*J ∣ -normalizedSeedConstant D T r B := by
    rcases hcases with hb | ⟨hb,hDo⟩
    · simpa [J,j,hb] using hF3
    · have hb1 : B≠1 := by rcases hb with h | h <;> omega
      have h4B : (4*B) ∣ 32 := by rcases hb with h | h <;> rw [h] <;> decide
      have hc4 : IsCoprime (4*B) (3:ℤ) := by rcases hb with h | h <;> rw [h] <;> decide
      have hp := h4B.trans (normalized_odd_product (by omega) hTp.le hDo (hT_odd hb1 hDo))
      have hnum : (4*B) ∣ 12*B*r*T^3 := ⟨3*r*T^3,by ring⟩
      have hf : (4*B) ∣ -normalizedSeedConstant D T r B := by
        unfold normalizedSeedConstant
        rw [neg_sub]
        exact hnum.sub hp
      have h := hc4.mul_dvd hf hF3
      have hEq : B*J=4*B*3 := by simp only [J,j,if_neg hb1]; ring
      rwa [hEq]
  have hbound : 6*T^2*J ≤ -normalizedSeedConstant D T r B := by
    unfold normalizedSeedConstant
    rcases hr with hr | ⟨hD9,hr⟩
    · have hdif : 0 ≤ T^2-D^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ T-D by omega) (show 0 ≤ T+D by omega)]
      have hcoef : 0 ≤ 12*B*T^3 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hsmallJ (sq_nonneg T),
        mul_nonneg hdif (show 0 ≤ D^2+3*T^2 by positivity),
        mul_nonneg (show 0 ≤ r-1 by omega) hcoef]
    · have hT24 : 24*D ≤ T := by
        have hu3 : 3 ≤ u := by omega
        have hep : 0 ≤ (u-3)*(u*(u+3)+1) := by positivity
        dsimp only [T]
        rcases hj with h | h <;> nlinarith only [hep,hu,h,hu3]
      have hrT : -12*B*r ≤ 2*T := by nlinarith only [hr,hT24]
      have hT2 : 4*D^2 ≤ T^2 := by
        have hh := mul_nonneg (show 0 ≤ T-2*D by omega) (show 0 ≤ T+2*D by omega)
        nlinarith only [hh]
      have hJ12 : J ≤ 12 := by dsimp only [J]; rcases hj with h | h <;> omega
      have hD2 : 6*J ≤ D^2 := by
        nlinarith only [hJ12,mul_nonneg (show 0 ≤ D-9 by omega) (show 0 ≤ D+9 by omega)]
      nlinarith only [mul_le_mul_of_nonneg_right hrT (show 0 ≤ T^3 by positivity),
        mul_le_mul_of_nonneg_right hT2 (sq_nonneg T),
        mul_le_mul_of_nonneg_right hD2 (sq_nonneg T),
        mul_nonneg (show 0 ≤ T^2-D^2 by nlinarith only [hT2,sq_nonneg D]) (sq_nonneg D)]
  obtain ⟨Q,X,L,K,hQ,hfit,hL,hK,hQT,hLX,hXE,hXA⟩ :=
    normalized_rational_widths D T r B J hD hDltT hJ hbound hrel hc ⟨u,hu⟩ hj3 hdiv
  have hmod : Q%2=1 ∧ X+Q ≡ 4 [ZMOD 8] ∧ D*(X+2*Q-4) ≡ T [ZMOD B] := by
    rcases hcases with rfl | ⟨hb,hDo⟩
    · have hJ3 : J=3 := by simp [J,j]
      rw [hJ3] at hrel hK hXA
      have hr8 := normalized_odd_square hrO
      have hh : Q%2=1 ∧ X+Q ≡ 4 [ZMOD 8] := by
        by_cases hDo : Odd D
        · have hUo := hUodd.mpr hDo
          have hTo : Even T := by
            dsimp only [T,j,if_pos rfl]
            exact ((by decide : Odd (9:ℤ)).mul hUo.pow).sub_odd (by decide)
          exact normalized_even_t_congruences D T r K Q X hTp
            (normalized_odd_square hDo) hTo hr8 ⟨u,hu⟩ hrel hK hQT hXA
        · have hUe : Even u := Int.not_odd_iff_even.mp (fun ho => hDo (hUodd.mp ho))
          have hTo : Odd T := by
            dsimp only [T,j,if_pos rfl]
            exact ((hUe.pow_of_ne_zero (by decide : (3:ℕ) ≠ 0)).mul_left 9).sub_odd (by decide)
          exact normalized_even_d_congruences D T r K Q X (Int.not_odd_iff_even.mp hDo)
            (normalized_odd_square hTo) hr8 hK hQT hXA
      exact ⟨hh.1,hh.2,Int.modEq_iff_dvd.mpr (one_dvd _)⟩
    · have hb1 : B≠1 := by rcases hb with h | h <;> omega
      have hJ12 : J=12 := by simp [J,j,hb1]
      rw [hJ12] at hXA
      exact normalized_odd_dt_congruences D T B K Q X hb
        (normalized_odd_square hDo) (normalized_odd_square (hT_odd hb1 hDo)) hQT hXA
  exact ⟨Q,X,L,K,T,hDltT,hQ,hfit,hL,hmod.1,hmod.2.1,hmod.2.2,hQT,hLX,hXE⟩

private theorem normalized_discriminant_not_square (e D L : ℤ) (he : 0 < e) (hD : 0 < D)
    (hL : 6*D^2 ≤ L) : ¬ IsSquare ((e*L)^2+12*(e*D)^2) := by
  rintro ⟨x,hx⟩
  have hdiv : e^2 ∣ x^2 := ⟨L^2+12*D^2,by simp only [pow_two] at *; linear_combination -hx⟩
  obtain ⟨y,hy⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp hdiv
  apply scaled_discriminant_not_square hD hL
  refine ⟨y,?_⟩
  rw [hy] at hx
  have hz : e^2*(L^2+12*D^2-y*y)=0 := by linear_combination hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ he.ne'))

set_option maxHeartbeats 800000 in
private theorem infinite_normalized_even_three_rational_matches (d : ℕ) (r : ℤ) (hd : 0 < d)
    (hde : Even d) (hd3 : 3 ∣ d) (hc : d.Coprime r.natAbs) (hr : 1 ≤ r ∨ (72 ≤ d ∧ -2*r < (d:ℤ))) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ r [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  obtain ⟨e,D,B,hD,hB,hcase⟩ := normalized_denominator_factorization d hde
  have he := Nat.pos_of_ne_zero (show e ≠ 0 by rintro rfl; simp at hB)
  have hDpos := Nat.pos_of_ne_zero (show D ≠ 0 by rintro rfl; simp_all)
  have he3 : ¬ 3 ∣ e := fun h => (by decide : ¬ (3:ℕ)∣8) (hB ▸ h.mul_right B)
  have hD3 : 3 ∣ D := (Nat.Prime.dvd_mul Nat.prime_three).mp (hD ▸ hd3) |>.resolve_left he3
  have hDle := Nat.le_of_dvd hDpos hD3
  have hrOddN : Odd r.natAbs := by
    have hc2 : (2:ℕ).Coprime r.natAbs := hc.of_dvd_left (even_iff_two_dvd.mp hde)
    simpa only [Nat.two_dvd_ne_zero, Nat.odd_iff] using
      (Nat.prime_two.coprime_iff_not_dvd.mp hc2)
  have hZcase : (B:ℤ)=1 ∨ ((B:ℤ)=2 ∨ (B:ℤ)=4) ∧ Odd (D:ℤ) := by exact_mod_cast hcase
  have hEZ : 0 < (e:ℤ) := by exact_mod_cast he
  have hDZ : 0 < (D:ℤ) := by exact_mod_cast hDpos
  have heB : (e:ℤ)*(B:ℤ)=8 := by exact_mod_cast hB
  have hdD : (d:ℤ)=(e:ℤ)*(D:ℤ) := by exact_mod_cast hD
  have hBZ : 0 < (B:ℤ) := by rcases hZcase with hb | ⟨hb | hb,_⟩ <;> omega
  have hrOdd : Odd r := Int.natAbs_odd.mp hrOddN
  have hrange : 1 ≤ r ∨ (9 ≤ (D:ℤ) ∧ -r*(B:ℤ) ≤ 4*(D:ℤ)) := by
    rcases hr with hr | ⟨hd72,hr⟩
    · exact Or.inl hr
    right
    have h72 : 72 ≤ (d:ℤ) := by exact_mod_cast hd72
    have he8 : (e:ℤ) ≤ 8 := by
      nlinarith only [heB,mul_nonneg hEZ.le (show 0 ≤ (B:ℤ)-1 by omega)]
    constructor
    · nlinarith only [h72,hdD,mul_le_mul_of_nonneg_right he8 hDZ.le]
    · have hh := mul_le_mul_of_nonneg_right hr.le hBZ.le
      have heq : (d:ℤ)*(B:ℤ)=8*(D:ℤ) := by
        rw [hdD,mul_right_comm,heB]
      linarith only [hh,heq]
  obtain ⟨Q,X,L,K,T,hT,hQ,hfit,hL,hQ2,hXQ,hCong,hQT,hLX,hXE⟩ :=
    normalized_rational_coordinates D r B (by exact_mod_cast hDle) hrange
      (by exact_mod_cast hD3) hrOdd hZcase
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨a,b,hab,hQB,hAX⟩ := recover_positive_seed_rows hQ1 hfit hQ2 hXQ
  have hL0 : 0 ≤ (e:ℤ)*L := mul_nonneg hEZ.le (by nlinarith only [hL,sq_nonneg (D:ℤ)])
  have ht : 0 < (e:ℤ)*T := mul_pos hEZ (hDZ.trans hT)
  have hqt : Q*((e:ℤ)*T)=(d:ℤ)+8*K := by linear_combination (e:ℤ)*hQT + K*heB - hdD
  have hlx : (e:ℤ)*L=3*((e:ℤ)*T)*X-(d:ℤ)*(Q^2+2) := by
    linear_combination (e:ℤ)*hLX+(Q^2+2)*hdD
  have heq : (d:ℤ)*Q*(Q^2+2)-96*r-3*((e:ℤ)*T)=24*K*X := by
    linear_combination (e:ℤ)*hXE+Q*(Q^2+2)*hdD+(12*r+3*K*X)*heB
  have hcon : (d:ℤ)*(X+2*Q-4) ≡ (e:ℤ)*T [ZMOD 8] := by
    obtain ⟨v,hv⟩ := hCong.dvd
    exact Int.modEq_iff_dvd.mpr ⟨v,by linear_combination (e:ℤ)*hv+v*heB-(X+2*Q-4)*hdD⟩
  have hTX : (e:ℤ)*T ≤ (d:ℤ)*X := by
    have hh : T ≤ (D:ℤ)*X := by
      nlinarith only [mul_nonneg (show 0 ≤ (D:ℤ)-1 by omega) (show 0 ≤ X by omega),hT,hQ,hfit]
    rw [hdD,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh hEZ.le
  obtain ⟨s,hs,hcop⟩ := assemble_rational_seed d r a b hab hd hc
    Q X ((e:ℤ)*L) ((e:ℤ)*T) K hQ1 hfit hL0 ht hTX hQB hAX hqt hlx heq hcon
  have hsq : ¬ IsSquare (s.l^2+12*(d:ℤ)^2) := by
    rw [hs,hdD]
    exact normalized_discriminant_not_square e D L hEZ hDZ hL
  have hlo : 6*(d:ℤ) ≤ s.l := by
    rw [hs,hdD]
    rw [show 6*((e:ℤ)*(D:ℤ))=(e:ℤ)*(6*(D:ℤ)) by ring]
    apply mul_le_mul_of_nonneg_left _ hEZ.le
    nlinarith only [hL,mul_nonneg hDZ.le (show 0 ≤ (D:ℤ)-1 by omega)]
  apply (infinite_scaled_lifts_from_discriminant s hd hlo hsq d hd).mono
  rintro μ ⟨hm,hperiod⟩
  exact ⟨hperiod.gcd_eq.symm.trans hcop,by simpa only [neg_neg] using hm⟩

end NormalizedRationalResidues

/-- Every reduced positive rational is matched by infinitely many tails whose
periods are coprime to its denominator. -/
theorem infinite_positive_rational_matches (d r : ℕ) (hd : 0 < d) (hr : 0 < r)
    (hc : d.Coprime r) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ (r:ℤ) [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  by_cases h3 : 3 ∣ d
  · by_cases ho : Odd d
    · exact infinite_positive_odd_rational_matches d r (by omega) ho hr hc
    · exact infinite_normalized_even_three_rational_matches d (r:ℤ) hd
        (Nat.not_odd_iff_even.mp ho) h3 (by simpa only [Int.natAbs_natCast] using hc)
        (Or.inl (by exact_mod_cast hr))
  · exact infinite_positive_rational_matches_prime_to_three d r hd hr h3

/-- A positive rational profile may have arbitrary components at the primes in
its denominator. -/
theorem infinite_profile_matches_agree_with_positive_rational (P : ResidueProfile) (d r : ℕ)
    (hd : 0 < d) (hr : 0 < r) (hc : d.Coprime r)
    (hP : ∀ m : ℕ, 0 < m → m.Coprime d → (d:ℤ)*(P.value m:ℤ) ≡ (r:ℤ) [ZMOD (m:ℤ)]) :
    {μ | profileMatches P μ}.Infinite := by
  apply (infinite_positive_rational_matches d r hd hr hc).mono
  rintro μ ⟨hm,he⟩
  exact profileMatches_of_scaled_modEq P hm he (hP _ (count_pos μ) hm)

open Filter in
/-- Eventual agreement with a reduced positive rational, at each modulus coprime
to its denominator, is sufficient for fiber growth along a diverging sequence. -/
theorem tendsto_fiber_along_positive_rational {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (d r : ℕ) (hd : 0 < d) (hr : 0 < r) (hc : d.Coprime r) (hf : Tendsto f l atTop)
    (h : ∀ m : ℕ, 0 < m → m.Coprime d → ∀ᶠ i in l, (d:ℤ)*(f i:ℤ) ≡ (r:ℤ) [ZMOD (m:ℤ)]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  apply tendsto_fiber_of_eventual_tail_matches (infinite_positive_rational_matches d r hd hr hc) hf
  rintro μ ⟨hm,he⟩
  filter_upwards [h _ (count_pos μ) hm] with i hi
  exact tailMatches_of_scaled_modEq hm he hi


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
/-- The unscaled seed also works for the remaining small even denominators.
The square test uses the integer square root on a finite range. -/
private theorem small_negative_even_discriminant (d r : ℕ) (hd : 0 < d) (hd' : d < 72)
    (h6 : 6 ∣ d) (hr : 0 < r) (hr' : 2*r < d) (hc : d.Coprime r) :
    ¬ IsSquare (((12*(d:ℤ)+96)*(r:ℤ)-6*(d:ℤ)-24)^2+12*(d:ℤ)^2) := by
  let delta (d r : ℕ) := ((12*d+96)*r-6*d-24)^2+12*d^2
  have hcheck : ∀ (a : Fin 12) (b : Fin 36), 0 < a.val → 0 < b.val → 2*b.val < 6*a.val →
      (6*a.val).Coprime b.val → (delta (6*a.val) b.val).sqrt^2 ≠ delta (6*a.val) b.val := by
    decide +kernel +revert
  obtain ⟨v,hv⟩ := h6
  have hnat : (delta d r).sqrt^2 ≠ delta d r := by
    have hh := hcheck ⟨v,by omega⟩ ⟨r,by omega⟩ (by simpa using (show 0 < v by omega))
      (by simpa using hr) (by simpa only [← hv] using hr') (by simpa only [← hv] using hc)
    rw [hv]
    exact hh
  have hp : 6*d+24 ≤ (12*d+96)*r := calc
    6*d+24 ≤ 12*d+96 := by omega
    _ = (12*d+96)*1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hr
  have hcast : (delta d r : ℤ) =
      ((12*(d:ℤ)+96)*(r:ℤ)-6*(d:ℤ)-24)^2+12*(d:ℤ)^2 := by
    dsimp only [delta]
    rw [Nat.sub_sub]
    push_cast [hp]
    ring
  rintro ⟨x,hx⟩
  have h : delta d r = x.natAbs^2 := by
    rw [← hcast] at hx
    simpa only [Int.natAbs_natCast,Int.natAbs_mul,pow_two] using congrArg Int.natAbs hx
  exact hnat (by rw [h,Nat.sqrt_eq'])

/-- Every reduced strictly negative rational has infinitely many matching tails
whose periods are coprime to its denominator. -/
theorem infinite_negative_rational_matches (d r : ℕ) (hd : 0 < d) (hr : 0 < r)
    (hc : d.Coprime r) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ -(r:ℤ) [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  by_cases ho : Odd d
  · exact infinite_negative_odd_rational_matches d r ho hr hc
  have he := Nat.not_odd_iff_even.mp ho
  by_cases hD2 : d=2
  · subst d
    exact infinite_negative_half_residue_matches r
      (by simpa only [Nat.two_dvd_ne_zero] using Nat.prime_two.coprime_iff_not_dvd.mp hc)
  have hD4 : 4 ≤ d := by have := even_iff_two_dvd.mp he; omega
  by_cases h3 : 3 ∣ d
  · by_cases hlarge : d ≤ 2*r
    · exact infinite_negative_even_rational_matches d r hD4 he hr hc (Or.inr hlarge)
    by_cases h72 : 72 ≤ d
    · exact infinite_normalized_even_three_rational_matches d (-(r:ℤ)) hd he h3
        (by simpa only [Int.natAbs_neg,Int.natAbs_natCast] using hc)
        (Or.inr ⟨h72,by
          have hh : 2*(r:ℤ) < (d:ℤ) := by exact_mod_cast (show 2*r < d by omega)
          linarith only [hh]⟩)
    · have h6 := (by decide : (2:ℕ).Coprime 3).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) h3
      have hs := small_negative_even_discriminant d r hd (by omega) h6 hr (by omega) hc
      exact infinite_negative_even_rational_matches_of_nonsquare d r hD4 he hr hc hs
  · exact infinite_negative_even_rational_matches d r hD4 he hr hc (Or.inl h3)

/-- Every reduced rational has infinitely many matching tails with periods
coprime to its denominator. -/
theorem infinite_rational_matches (d : ℕ) (z : ℤ) (hd : 0 < d) (hc : d.Coprime z.natAbs) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime d ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ z [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  cases z with
  | ofNat r =>
    by_cases hz : r=0
    · subst r
      have h1 : d=1 := by simpa using hc
      subst d
      exact infinite_odd_rational_matches 1 0 (by decide) (by decide)
    exact infinite_positive_rational_matches d r hd (by omega) hc
  | negSucc r =>
    rw [show Int.negSucc r = -((r+1:ℕ):ℤ) by simp [Int.negSucc_eq]]
    exact infinite_negative_rational_matches d (r+1) hd (by omega) hc

/-- A reduced rational profile can be changed freely at all primes dividing its
denominator while retaining infinitely many matching tails. -/
theorem infinite_profile_matches_agree_with_rational (P : ResidueProfile) (d : ℕ) (z : ℤ)
    (hd : 0 < d) (hc : d.Coprime z.natAbs)
    (hP : ∀ m : ℕ, 0 < m → m.Coprime d → (d:ℤ)*(P.value m:ℤ) ≡ z [ZMOD (m:ℤ)]) :
    {μ | profileMatches P μ}.Infinite := by
  apply (infinite_rational_matches d z hd hc).mono
  rintro μ ⟨hm,he⟩
  exact profileMatches_of_scaled_modEq P hm he (hP _ (count_pos μ) hm)

open Filter in
/-- The fibers grow along any diverging sequence that eventually agrees with a
reduced rational at each modulus coprime to its denominator. -/
theorem tendsto_fiber_along_rational {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (d : ℕ) (z : ℤ) (hd : 0 < d) (hc : d.Coprime z.natAbs) (hf : Tendsto f l atTop)
    (h : ∀ m : ℕ, 0 < m → m.Coprime d → ∀ᶠ i in l, (d:ℤ)*(f i:ℤ) ≡ z [ZMOD (m:ℤ)]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  apply tendsto_fiber_of_eventual_tail_matches (infinite_rational_matches d z hd hc) hf
  rintro μ ⟨hm,he⟩
  filter_upwards [h _ (count_pos μ) hm] with i hi
  exact tailMatches_of_scaled_modEq hm he hi

open Filter in
/-- Factorial exponents with any fixed positive offset give diverging fibers for
all bases greater than one and positive coefficients coprime to the base. -/
theorem tendsto_fiber_along_shifted_factorial_powers (b c k a : ℕ) (hb : 1 < b)
    (hc : c.Coprime b) (hk : 0 < k) :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram |
      subdiagramCount μ = c*b^(j.factorial-k)-a}) atTop atTop := by
  have hcp : 0 < c := by
    by_contra! hn
    have h0 : c=0 := by omega
    simp [h0] at hc
    omega
  apply tendsto_fiber_along_shifted_powers_of_scaled_matches b c k a hb hcp hk
  exact infinite_rational_matches (b^k) ((c:ℤ)-((b^k:ℕ):ℤ)*a)
    (pow_pos (by omega) _) (shiftedPowerNumerator_coprime hc k a)

open Filter in
/-- Every fixed positive exponent offset is allowed for shifted factorial powers
of two. The multiplicative coefficient can be any positive odd integer. -/
theorem tendsto_fiber_along_all_shifted_dyadic_factorial_powers (c k a : ℕ) (hc : Odd c)
    (hk : 0 < k) :
    Tendsto (fun j : ℕ => Set.ncard {μ : YoungDiagram |
      subdiagramCount μ = c*2^(j.factorial-k)-a}) atTop atTop := by
  have hc2 : c.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa only [Nat.two_dvd_ne_zero, Nat.odd_iff] using hc)).symm
  exact tendsto_fiber_along_shifted_factorial_powers 2 c k a (by decide) hc2 hk


/-- The period-one seed gives a negative rational with any requested period
congruence, whenever its Pell discriminant is nonsquare. -/
theorem infinite_negative_rational_matches_period_one_of_nonsquare (d r P : ℕ)
    (hd : 0 < d) (hr : 0 < r) (hP : 0 < P)
    (hsq : ¬ IsSquare ((6*(d:ℤ)+72*(r:ℤ))^2+12*(d:ℤ)^2)) :
    {μ : YoungDiagram | subdiagramCount μ ≡ 1 [MOD P] ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ -(r:ℤ) [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  let l := 6*(d:ℤ)+72*(r:ℤ)
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr
  apply (infinite_scaled_lifts_from_signed_period d P hd hP r l 0 0
    (by dsimp only [l]; linarith only [hd',hr']) hsq
    (by dsimp only [threeRowsScaledEquation,l]; ring)
    (by dsimp only [l]; norm_num; linarith only [hd',hr'])
    ⟨-(r:ℤ), by dsimp only [l]; ring⟩).mono
  rintro μ ⟨hm,hc⟩
  have he : (1:ℤ) ≡ (subdiagramCount μ:ℤ) [ZMOD (P:ℤ)] := by simpa using hc
  exact ⟨Int.natCast_modEq_iff.mp he.symm,hm⟩

/-- A positive denominator prime to three allows a choice of periods coprime
to any specified positive integer, for every integral numerator. -/
theorem infinite_rational_matches_prime_to_prescribed (d P : ℕ) (z : ℤ)
    (hd : 0 < d) (hP : 0 < P) (h3 : ¬ 3 ∣ d) :
    {μ : YoungDiagram | (subdiagramCount μ).Coprime P ∧
      (d:ℤ)*(tailBase μ:ℤ) ≡ z [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  have hd3 : ¬ (3:ℤ) ∣ (d:ℤ) := by exact_mod_cast h3
  cases z with
  | ofNat r =>
    by_cases hr : r=0
    · subst r
      apply (infinite_nonnegative_residue_matches_period_one 0 P hP).mono
      rintro μ ⟨hc,hm⟩
      have hcc : (subdiagramCount μ).Coprime P := Nat.coprime_of_mul_modEq_one 1
        (by simpa only [Nat.mul_one] using hc)
      refine ⟨hcc,?_⟩
      change (d:ℤ)*(tailBase μ:ℤ) ≡ 0 [ZMOD (subdiagramCount μ:ℤ)]
      exact (Int.natCast_modEq_iff.mpr hm).mul_left _ |>.trans (by simp)
    have hex := infinite_positive_rational_matches_from_signed_seed_period d 1 r P hd (by decide)
      (Nat.pos_of_ne_zero hr) hP ⟨3*d,by ring⟩ (by
        dsimp
        apply nonsquare_of_three_dvd_l hd3
        exact ⟨2*(d:ℤ)+8*(r:ℤ),by ring⟩)
    apply hex.mono
    rintro μ ⟨hC,hR⟩
    obtain ⟨j,hj⟩ := hC.dvd
    have he : (subdiagramCount μ:ℤ) = -1+(P:ℤ)*j := by norm_num at hj; linarith only [hj]
    have hcop : IsCoprime (P:ℤ) (subdiagramCount μ:ℤ) := by
      rw [he]
      exact (isCoprime_one_right.neg_right).add_mul_left_right j
    refine ⟨hcop.natCoprime.symm,?_⟩
    change (d:ℤ)*(tailBase μ:ℤ) ≡ (r:ℤ) [ZMOD (subdiagramCount μ:ℤ)]
    simpa only [one_mul] using hR
  | negSucc r =>
    rw [show Int.negSucc r = -((r+1:ℕ):ℤ) by simp [Int.negSucc_eq]]
    apply (infinite_negative_rational_matches_period_one_of_nonsquare d (r+1) P hd (by omega) hP
      (nonsquare_of_three_dvd_l hd3 ⟨2*(d:ℤ)+24*((r+1:ℕ):ℤ),by ring⟩)).mono
    rintro μ ⟨hc,hm⟩
    exact ⟨Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hc),hm⟩

/-- Any finite set of prime components of a rational profile may change
when the denominator is prime to three. -/
theorem infinite_profile_matches_rational_away_finite_primes (R : ResidueProfile)
    (d P : ℕ) (z : ℤ) (hd : 0 < d) (hP : 0 < P) (h3 : ¬ 3 ∣ d)
    (h : ∀ m : ℕ, 0 < m → m.Coprime P → (d:ℤ)*(R.value m:ℤ) ≡ z [ZMOD (m:ℤ)]) :
    {μ | profileMatches R μ}.Infinite := by
  apply (infinite_rational_matches_prime_to_prescribed d (d*P) z hd (Nat.mul_pos hd hP) h3).mono
  rintro μ ⟨hc,hm⟩
  obtain ⟨hcd,hcP⟩ := Nat.coprime_mul_iff_right.mp hc
  exact profileMatches_of_scaled_modEq R hcd hm (h _ (count_pos μ) hcP)


section HookLocalResidues

private def hookVariancePolynomial {A : Type*} [CommRing A] (b H : A) : A :=
  (b+1)*(b*H)*((b-1)*(1+b*H)+3*(b+1))

/-- The two choices for the hook count are the inverse of `1-2*r` and the
constant `-3`. On the second branch the first-row width is `3*r-1`. -/
private theorem hook_local_coordinates_of_units {A : Type*} [CommRing A] (r : A)
    (h3 : IsUnit (3:A)) (h : IsUnit (1-2*r) ∨ IsUnit (3*r-1)) :
    ∃ b H v : A, (1+b*H)*v=1 ∧ 24*r*(1+b*H)=hookVariancePolynomial b H := by
  rcases h with h | h
  · obtain ⟨u,hu⟩ := h
    have hv : (1-2*r)*(↑(u⁻¹):A)=1 := by rw [← hu]; exact u.mul_inv
    refine ⟨1,(↑(u⁻¹):A)-1,1-2*r,?_,?_⟩
    · linear_combination hv
    · dsimp only [hookVariancePolynomial]
      linear_combination -12*hv
  · obtain ⟨u,hu⟩ := h
    obtain ⟨s,hs⟩ := h3.neg
    let b := 3*r-1
    let H := -4*(↑(u⁻¹):A)
    have hu' : b*(↑(u⁻¹):A)=1 := by dsimp only [b]; rw [← hu]; exact u.mul_inv
    have he : b*H = -4 := by dsimp only [H]; linear_combination -4*hu'
    have hv : (-3:A)*(↑(s⁻¹):A)=1 := by rw [← hs]; exact s.mul_inv
    refine ⟨b,H,(↑(s⁻¹):A),?_,?_⟩
    · rw [he,show (1:A)+(-4) = -3 by ring]
      exact hv
    · dsimp only [hookVariancePolynomial]
      rw [he]
      dsimp only [b]
      ring

private theorem hook_local_coordinates_prime_power (p e : ℕ) (hp : p.Prime) (he : 0 < e)
    (hc : (p^e).Coprime 6) (r : ZMod (p^e)) :
    ∃ b H v : ZMod (p^e), (1+b*H)*v=1 ∧ 24*r*(1+b*H)=hookVariancePolynomial b H := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply hook_local_coordinates_of_units r
  · exact (ZMod.isUnit_iff_coprime 3 (p^e)).mpr
      (hc.coprime_dvd_right (by decide : (3:ℕ)∣6)).symm
  by_cases h1 : IsUnit (1-2*r)
  · exact Or.inl h1
  right
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have hzero (x : ZMod (p^e)) (hx : ¬ IsUnit x) : f x = 0 := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp he,not_not] at hx
    rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]
    exact hx
  by_contra h2
  have hA := hzero _ h1
  have hB := hzero _ h2
  simp only [map_sub,map_mul,map_one,map_ofNat] at hA hB
  exact one_ne_zero (show (1:ZMod p)=0 by linear_combination 3*hA+2*hB)

private theorem hook_local_coordinates (m : ℕ) (hc : m.Coprime 6) (r : ZMod m) :
    ∃ b H v : ZMod m, (1+b*H)*v=1 ∧ 24*r*(1+b*H)=hookVariancePolynomial b H := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact ((by decide : ¬ (0:ℕ).Coprime 6) hc).elim
  | one => exact ⟨0,0,0,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | prime_pow p e hp he => exact hook_local_coordinates_prime_power p e hp he hc r
  | coprime s t _ _ hcst ihs iht =>
    obtain ⟨hcs,hct⟩ := Nat.coprime_mul_iff_left.mp hc
    let f := ZMod.chineseRemainder hcst
    obtain ⟨b,H,v,hv,hr⟩ := ihs hcs (f r).1
    obtain ⟨b',H',v',hv',hr'⟩ := iht hct (f r).2
    refine ⟨f.symm (b,b'),f.symm (H,H'),f.symm (v,v'),f.injective ?_,f.injective ?_⟩
    · rw [map_mul,map_add,map_mul,map_one,RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
      exact Prod.ext hv hv'
    · dsimp only [hookVariancePolynomial] at hr hr' ⊢
      simp only [map_mul,map_add,map_sub,map_one,map_ofNat,RingEquiv.apply_symm_apply]
      exact Prod.ext hr hr'
private theorem firstRowSquareSum_prependRow (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    firstRowSquareSum (prependRow w μ hw) =
      ∑ k ∈ Finset.range (w+1), k^2 * subdiagramCount (capWidth k μ) :=
  sum_firstRow_function_prependRow (fun k => k^2) μ hw

private theorem hookDiagram_square_moment (b h : ℕ) (hb : 1 ≤ b) :
    6*firstRowSquareSum (hookDiagram b h hb) = (h+1)*b*(b+1)*(2*b+1) := by
  have hcap (k : ℕ) : subdiagramCount (capWidth (k+1) (oneColumn h)) = h+1 := by
    rw [capWidth_eq_self ((oneColumn_width_le h).trans (Nat.succ_le_succ (Nat.zero_le _))),
      oneColumn_count]
  unfold hookDiagram
  rw [firstRowSquareSum_prependRow]
  clear hb
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show b.succ+1=(b+1)+1 by omega,Finset.sum_range_succ,hcap,mul_add,ih]
    ring

private theorem hook_variance_polynomial_mod (n b h : ℕ) (hb : 1 ≤ b) :
    let σ := hookDiagram b h hb
    12*((subdiagramCount σ:ZMod n)*(firstRowSquareSum σ:ZMod n)-(firstRowSum σ:ZMod n)^2) =
      hookVariancePolynomial (b:ZMod n) ((h:ZMod n)+1) := by
  let σ := hookDiagram b h hb
  let L : ZMod n := subdiagramCount σ
  let S : ZMod n := firstRowSum σ
  let T : ZMod n := firstRowSquareSum σ
  let B : ZMod n := b
  let H : ZMod n := (h:ZMod n)+1
  obtain ⟨hc,hs⟩ := hookDiagram_moments b h hb
  have hL : L=1+B*H := by
    simpa only [L,B,H,σ,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
      congrArg (fun z : ℕ => (z:ZMod n)) hc
  have hS : 2*S=B*H*(B+1) := by
    have he : 2*firstRowSum σ=b*(h+1)*(b+1) := hs.trans (by ring)
    simpa only [S,B,H,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using congrArg (fun z : ℕ => (z:ZMod n)) he
  have hT : 6*T=B*H*(B+1)*(2*B+1) := by
    have he : 6*firstRowSquareSum σ=b*(h+1)*(b+1)*(2*b+1) :=
      (hookDiagram_square_moment b h hb).trans (by ring)
    simpa only [T,B,H,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using congrArg (fun z : ℕ => (z:ZMod n)) he
  change 12*(L*T-S^2)=hookVariancePolynomial B H
  dsimp only [hookVariancePolynomial]
  linear_combination 2*L*hT - 3*(2*S+B*H*(B+1))*hS +
    B*H*(B+1)*(2*(2*B+1))*hL

set_option maxHeartbeats 600000 in
private theorem exists_local_tail_residues_with_period_class (m n r u Bound : ℕ)
    (hn : 0 < n) (hc : n.Coprime 6) (hmn : m ∣ n) (hmu : m ∣ u) :
    ∃ a b h : ℕ, ∃ hb : 1 ≤ b, ∃ hab : (hookDiagram b h hb).rowLen 0 ≤ a,
      let μ := prependRow a (hookDiagram b h hb) hab
      Bound < a ∧ subdiagramCount μ ≡ u [MOD n] ∧ tailBase μ ≡ r [MOD m] := by
  have : NeZero n := ⟨hn.ne'⟩
  have hu2 : IsUnit (2:ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr
    (hc.coprime_dvd_right (by decide : (2:ℕ)∣6)).symm
  have hu3 : IsUnit (3:ZMod n) := (ZMod.isUnit_iff_coprime 3 n).mpr
    (hc.coprime_dvd_right (by decide : (3:ℕ)∣6)).symm
  have hu24 : IsUnit (24:ZMod n) := by
    rw [show (24:ZMod n)=(2:ZMod n)^3*3 by ring]
    exact (hu2.pow _).mul hu3
  obtain ⟨b₀,H,v,hv,hr⟩ := hook_local_coordinates n hc (r:ZMod n)
  have hw := hu2.unit_spec
  let w := hu2.unit
  change (↑w:ZMod n)=2 at hw
  have hw2 : (2:ZMod n)*(↑(w⁻¹):ZMod n)=1 := by rw [← hw]; exact w.mul_inv
  let L := 1+b₀*H
  let a₀ := ((u:ZMod n)+(↑(w⁻¹):ZMod n)*(b₀+1)*b₀*H)*v
  have hA : 2*(a₀*L)=2*(u:ZMod n)+(b₀+1)*b₀*H := by
    have he : a₀*L=(u:ZMod n)+(↑(w⁻¹):ZMod n)*(b₀+1)*b₀*H := by
      dsimp only [a₀]
      rw [mul_assoc,mul_comm v L,show L*v=1 from hv,mul_one]
    linear_combination 2*he+(b₀+1)*b₀*H*hw2
  let a := (a₀-1).val+(Bound+(b₀.val+n)+1)*n
  let b := b₀.val+n
  let h := H.val+n-1
  have hb : 1 ≤ b := by dsimp only [b]; omega
  have ha : Bound+b+1 ≤ a := by
    have hh := Nat.le_mul_of_pos_right (Bound+b+1) hn
    dsimp only [b,a] at *
    omega
  let σ := hookDiagram b h hb
  have hab : σ.rowLen 0 ≤ a := by
    dsimp only [σ,hookDiagram]
    rw [rowLen_prependRow]
    omega
  let μ := prependRow a σ hab
  have ha' : (a:ZMod n)+1=a₀ := by
    dsimp only [a]
    push_cast
    rw [ZMod.natCast_self]
    simp
  have hb' : (b:ZMod n)=b₀ := by simp [b]
  have hh' : (h:ZMod n)+1=H := by
    have hEq : h+1=H.val+n := Nat.sub_add_cancel (by omega)
    exact_mod_cast (show ((h+1:ℕ):ZMod n)=H by rw [hEq]; simp)
  have hL : (subdiagramCount σ:ZMod n)=L := by
    have he := (hookDiagram_moments b h hb).1
    change subdiagramCount σ = _ at he
    rw [he]
    push_cast
    rw [hb',hh']
  have hS : 2*(firstRowSum σ:ZMod n)=(b₀+1)*b₀*H := by
    have he := congrArg (fun z : ℕ => (z:ZMod n)) (hookDiagram_moments b h hb).2
    change ((2*firstRowSum σ:ℕ):ZMod n) = _ at he
    push_cast at he
    rw [hb',hh'] at he
    linear_combination he
  have hM : (subdiagramCount μ:ZMod n)=(u:ZMod n) := by
    have he := congrArg (fun z : ℕ => (z:ZMod n)) (subdiagramCount_prependRow_add_firstRowSum σ hab)
    push_cast at he
    rw [ha',hL] at he
    apply hu2.mul_right_inj.mp
    change 2*(subdiagramCount μ:ZMod n)=2*(u:ZMod n)
    linear_combination 2*he+hA-hS
  have hmod : subdiagramCount μ ≡ u [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hM
  have hdM : m ∣ subdiagramCount μ := Nat.modEq_zero_iff_dvd.mp
    ((hmod.of_dvd hmn).trans (Nat.modEq_zero_iff_dvd.mpr hmu))
  have htail : tailBase μ ≡ r [MOD m] := by
    let f := ZMod.castHom hmn (ZMod m)
    have he := hook_variance_polynomial_mod n b h hb
    change 12*((subdiagramCount σ:ZMod n)*(firstRowSquareSum σ:ZMod n)-(firstRowSum σ:ZMod n)^2) =
      hookVariancePolynomial (b:ZMod n) ((h:ZMod n)+1) at he
    rw [hb',hh',← hr] at he
    change _ = 24*(r:ZMod n)*L at he
    rw [← hL] at he
    have hsum := congrArg f he
    simp only [map_mul,map_sub,map_pow,map_ofNat,map_natCast] at hsum
    have ht := (tailBase_prependRow_scaled_modEq σ hab).of_dvd (Int.natCast_dvd_natCast.mpr hdM)
    have hvar := (ZMod.intCast_eq_intCast_iff _ _ m).mpr ht
    simp only [rowVarianceNumerator,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at hvar
    have hvL : IsUnit (subdiagramCount σ:ZMod m) := by
      have h := congrArg f (hL ▸ (show L*v=1 from hv))
      have hv' : (subdiagramCount σ:ZMod m)*f v=1 := by
        simpa only [map_mul,map_one,map_natCast] using h
      exact IsUnit.of_mul_eq_one _ hv'
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hprod : IsUnit (24*(subdiagramCount σ:ZMod m)) := (by simpa only [map_ofNat] using hu24.map f : IsUnit (24:ZMod m)).mul hvL
    apply hprod.mul_right_inj.mp
    linear_combination 12*hvar+hsum
  exact ⟨a,b,h,hb,hab,by omega,hmod,htail⟩

private theorem rowLen_two_prepend_hook_le (a b h : ℕ) (hb : 1 ≤ b)
    (hab : (hookDiagram b h hb).rowLen 0 ≤ a) :
    (prependRow a (hookDiagram b h hb) hab).rowLen 2 ≤ 1 := by
  let σ := hookDiagram b h hb
  by_contra! he
  have hm : (2,1) ∈ prependRow a σ hab := YoungDiagram.mem_iff_lt_rowLen.mpr he
  have hσ : (1,1) ∈ σ := mem_prependRow_succ.mp
    (show (1+1,1) ∈ prependRow a σ hab from hm)
  have hcol : (0,1) ∈ oneColumn h := mem_prependRow_succ.mp
    (show (0+1,1) ∈ prependRow b (oneColumn h) ((oneColumn_width_le h).trans hb) from hσ)
  exact (not_lt_of_ge (oneColumn_width_le h)) (YoungDiagram.mem_iff_lt_rowLen.mp hcol)

/-- The first two rows over a column can realize every prescribed tail residue
modulo `m` while their periods occupy any prescribed class modulo `n` that
consists of multiples of `m`. The larger modulus must be coprime to six. -/
theorem infinite_local_tail_residues_with_period_class (m n r u : ℕ)
    (hn : 0 < n) (hc : n.Coprime 6) (hmn : m ∣ n) (hmu : m ∣ u) :
    {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ ≡ u [MOD n] ∧
      tailBase μ ≡ r [MOD m]}.Infinite := by
  intro hf
  obtain ⟨Bound,hBound⟩ := (hf.image fun μ => μ.rowLen 0).bddAbove
  obtain ⟨a,b,h,hb,hab,ha,hmod,htail⟩ :=
    exists_local_tail_residues_with_period_class m n r u Bound hn hc hmn hmu
  let σ := hookDiagram b h hb
  let μ := prependRow a σ hab
  have hshape := rowLen_two_prepend_hook_le a b h hb hab
  have hμ : μ ∈ {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ ≡ u [MOD n] ∧
      tailBase μ ≡ r [MOD m]} := ⟨hshape,hmod,htail⟩
  have hle := hBound (Set.mem_image_of_mem (fun μ => μ.rowLen 0) hμ)
  change μ.rowLen 0 ≤ Bound at hle
  dsimp only [μ] at hle
  rw [rowLen_prependRow] at hle
  omega

/-- A compatible profile can be matched at any prescribed modulus coprime to
six by periods that are congruent to that modulus modulo its square. -/
theorem infinite_local_tail_residues_of_profile (R : ResidueProfile) (m : ℕ)
    (hm : 0 < m) (hc : m.Coprime 6) :
    {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ ≡ m [MOD m^2] ∧
      tailBase μ ≡ R.value m [MOD m]}.Infinite :=
  infinite_local_tail_residues_with_period_class m (m^2) (R.value m) m
    (pow_pos hm _) (hc.pow_left _) (dvd_pow_self m (by decide)) dvd_rfl


/-- Lift a simple root whose derivative is one modulo three. -/
private theorem quadratic_mod_three_pow (b c x₀ : ℤ)
    (hroot : (3:ℤ) ∣ x₀^2+b*x₀+c) (hder : 2*x₀+b ≡ 1 [ZMOD 3]) (e : ℕ) :
    ∃ x : ℤ, x ≡ x₀ [ZMOD 3] ∧ (3:ℤ)^(e+1) ∣ x^2+b*x+c := by
  induction e with
  | zero => exact ⟨x₀,Int.ModEq.refl _,by simpa using hroot⟩
  | succ e ih =>
    obtain ⟨x,hx,k,hk⟩ := ih
    let M : ℤ := 3^(e+1)
    let y := x-M*k
    have hM : (3:ℤ) ∣ M := dvd_pow_self 3 (by omega)
    have hdy : y ≡ x₀ [ZMOD 3] := by
      refine (Int.modEq_iff_dvd.mpr ?_ : y ≡ x [ZMOD 3]).trans hx
      simpa only [y,sub_sub_cancel] using hM.mul_right k
    have hd : 2*x+b ≡ 1 [ZMOD 3] := ((hx.mul_left 2).add_right b).trans hder
    obtain ⟨t,ht⟩ := hd.dvd
    obtain ⟨m,hm⟩ := hM
    refine ⟨y,hdy,k*t+m*k^2,?_⟩
    change x^2+b*x+c=M*k at hk
    change y^2+b*y+c=M*3*(k*t+m*k^2)
    dsimp only [y]
    linear_combination hk+M*k*ht+M*k^2*hm

private theorem hook_two_three_root (r e : ℕ) (he : 0 < e) (hr : r%3=2) :
    ∃ H : ZMod (3^e), IsUnit (1+2*H) ∧ H*(H+5)=2*(r:ZMod (3^e))*(1+2*H) := by
  have : NeZero (3^e) := ⟨pow_ne_zero _ (by decide)⟩
  have hR : (3:ℤ) ∣ (r:ℤ)-2 := by
    have hm : r ≡ 2 [MOD 3] := by exact hr
    exact (Int.natCast_modEq_iff.mpr hm.symm).dvd
  obtain ⟨k,hk⟩ := hR
  have hroot : (3:ℤ) ∣ (2:ℤ)^2+(5-4*(r:ℤ))*2-2*(r:ℤ) :=
    ⟨-2-10*k,by linear_combination -10*hk⟩
  have hder : 2*2+(5-4*(r:ℤ)) ≡ 1 [ZMOD 3] :=
    Int.modEq_iff_dvd.mpr ⟨4*k,by linear_combination 4*hk⟩
  obtain ⟨x,hx,hd⟩ := quadratic_mod_three_pow (5-4*(r:ℤ)) (-2*(r:ℤ)) 2 (by simpa only [sub_eq_add_neg,neg_mul] using hroot) hder (e-1)
  rw [Nat.sub_add_cancel he] at hd
  refine ⟨(x:ZMod (3^e)),?_,?_⟩
  · let f := ZMod.castHom (dvd_pow_self 3 he.ne') (ZMod 3)
    have hfx : f (x:ZMod (3^e))=(2:ZMod 3) := by
      rw [map_intCast]
      exact (ZMod.intCast_eq_intCast_iff _ _ 3).mpr hx
    have he' : f (1+2*(x:ZMod (3^e))) ≠ 0 := by
      rw [map_add,map_mul,map_one,map_ofNat,hfx]
      decide
    by_contra h
    let X := (1+2*(x:ZMod (3^e)))
    change ¬ IsUnit X at h
    rw [← ZMod.natCast_zmod_val X,ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three he,not_not] at h
    apply he'
    change f X=0
    rw [← ZMod.natCast_zmod_val X,map_natCast,ZMod.natCast_eq_zero_iff]
    exact h
  · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (show ((3^e:ℕ):ℤ) ∣ _ by exact_mod_cast hd)
    push_cast at h
    linear_combination h

private theorem prepend_hook_moments (a b h : ℕ) (hb : 1 ≤ b)
    (hab : (hookDiagram b h hb).rowLen 0 ≤ a) :
    let μ := prependRow a (hookDiagram b h hb) hab
    let H : ℤ := (h:ℤ)+1
    2*(subdiagramCount μ:ℤ)=2*((a:ℤ)+1)*(1+(b:ℤ)*H)-(b:ℤ)*H*((b:ℤ)+1) ∧
      6*(firstRowSum μ:ℤ)=3*(a:ℤ)*((a:ℤ)+1)*(1+(b:ℤ)*H)+(b:ℤ)*H*(1-(b:ℤ)^2) := by
  let σ := hookDiagram b h hb
  let μ := prependRow a σ hab
  let H : ℤ := (h:ℤ)+1
  obtain ⟨hc,hs⟩ := hookDiagram_moments b h hb
  have hC : (subdiagramCount σ:ℤ)=1+(b:ℤ)*H := by dsimp only [σ,H]; exact_mod_cast hc
  have hS : 2*(firstRowSum σ:ℤ)=H*(b:ℤ)*((b:ℤ)+1) := by dsimp only [σ,H]; exact_mod_cast hs
  have hT : 6*(firstRowSquareSum σ:ℤ)=H*(b:ℤ)*((b:ℤ)+1)*(2*(b:ℤ)+1) := by
    dsimp only [σ,H]
    exact_mod_cast hookDiagram_square_moment b h hb
  have h1 : (subdiagramCount μ:ℤ)+(firstRowSum σ:ℤ)=((a:ℤ)+1)*(subdiagramCount σ:ℤ) := by
    exact_mod_cast subdiagramCount_prependRow_add_firstRowSum σ hab
  have h2 : 2*(firstRowSum μ:ℤ)+(firstRowSquareSum σ:ℤ)=
      (a:ℤ)*((a:ℤ)+1)*(subdiagramCount σ:ℤ)+(firstRowSum σ:ℤ) := by
    exact_mod_cast firstRowSum_prependRow_moment σ hab
  constructor
  · linear_combination 2*h1-hS+2*((a:ℤ)+1)*hC
  · have h3 : 12*(firstRowSum μ:ℤ)=6*(a:ℤ)*((a:ℤ)+1)*(1+(b:ℤ)*H)+2*(b:ℤ)*H*(1-(b:ℤ)^2) := by
      linear_combination 6*h2-hT+3*hS+6*(a:ℤ)*((a:ℤ)+1)*hC
    linarith only [h3]

private def hookMomentPrecision (n : ℕ) : ℕ := n*n.gcd 6

private theorem hookMomentPrecision_pos {n : ℕ} (hn : 0 < n) : 0 < hookMomentPrecision n :=
  Nat.mul_pos hn (Nat.gcd_pos_of_pos_left _ hn)

private theorem hookMomentPrecision_coprime {s t : ℕ} (h : s.Coprime t) :
    (hookMomentPrecision s).Coprime (hookMomentPrecision t) := by
  have hd (n : ℕ) : hookMomentPrecision n ∣ n^2 := by
    rw [pow_two]
    exact mul_dvd_mul dvd_rfl (Nat.gcd_dvd_left _ _)
  exact ((h.pow_left 2).pow_right 2).coprime_dvd_left (hd s) |>.coprime_dvd_right (hd t)

private theorem hookMomentPrecision_div_gcd (n : ℕ) :
    hookMomentPrecision n / (hookMomentPrecision n).gcd 6 = n := by
  let a := n%6
  have ha : a < 6 := Nat.mod_lt _ (by decide)
  have hh : a ≡ n [MOD 6] := Nat.mod_modEq _ _
  have hg := hh.gcd_eq
  have he : (hookMomentPrecision n).gcd 6 = n.gcd 6 := by
    change (n*n.gcd 6).gcd 6 = n.gcd 6
    rw [← hg]
    rw [← (hh.mul_right (a.gcd 6)).gcd_eq]
    interval_cases h : a <;> decide
  rw [he,hookMomentPrecision]
  by_cases h : n=0
  · subst n
    decide
  exact Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h))

private theorem prepend_hook_moments_modEq (n a b h a' b' h' : ℕ) (hn : 0 < n)
    (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (hab : (hookDiagram b h hb).rowLen 0 ≤ a) (hab' : (hookDiagram b' h' hb').rowLen 0 ≤ a')
    (ha : a ≡ a' [MOD hookMomentPrecision n]) (hbmod : b ≡ b' [MOD hookMomentPrecision n])
    (hh : h ≡ h' [MOD hookMomentPrecision n]) :
    let μ := prependRow a (hookDiagram b h hb) hab
    let ν := prependRow a' (hookDiagram b' h' hb') hab'
    subdiagramCount μ ≡ subdiagramCount ν [MOD n] ∧ firstRowSum μ ≡ firstRowSum ν [MOD n] := by
  let μ := prependRow a (hookDiagram b h hb) hab
  let ν := prependRow a' (hookDiagram b' h' hb') hab'
  let K := hookMomentPrecision n
  have haZ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
  have hbZ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hbmod
  have hhZ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  obtain ⟨hM,hS⟩ := prepend_hook_moments a b h hb hab
  obtain ⟨hM',hS'⟩ := prepend_hook_moments a' b' h' hb' hab'
  have hEq (x y : ℕ) (h : 6*(x:ZMod K)=6*(y:ZMod K)) : x ≡ y [MOD n] := by
    have hm : 6*x ≡ 6*y [MOD K] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact h)
    have he := hm.cancel_left_div_gcd (hookMomentPrecision_pos hn)
    rwa [hookMomentPrecision_div_gcd] at he
  constructor
  · have hc := congrArg (fun z : ℤ => (z:ZMod K)) hM
    have hc' := congrArg (fun z : ℤ => (z:ZMod K)) hM'
    push_cast at hc hc'
    rw [haZ,hbZ,hhZ] at hc
    exact hEq _ _ (by linear_combination 3*hc-3*hc')
  · have hs := congrArg (fun z : ℤ => (z:ZMod K)) hS
    have hs' := congrArg (fun z : ℤ => (z:ZMod K)) hS'
    push_cast at hs hs'
    rw [haZ,hbZ,hhZ] at hs
    exact hEq _ _ (hs.trans hs'.symm)

private def HookResidue (m n r u : ℕ) : Prop :=
  ∃ a b h : ℕ, ∃ hb : 1 ≤ b, ∃ hab : (hookDiagram b h hb).rowLen 0 ≤ a,
    let μ := prependRow a (hookDiagram b h hb) hab
    subdiagramCount μ ≡ u [MOD n] ∧ firstRowSum μ+r ≡ 0 [MOD m]

private theorem tail_residue_iff_firstRowSum {μ : YoungDiagram} {m r : ℕ}
    (hm : m ∣ subdiagramCount μ) :
    tailBase μ ≡ r [MOD m] ↔ firstRowSum μ+r ≡ 0 [MOD m] := by
  have ht := subdiagramCount_prependRow_add_firstRowSum μ (tailWidth_le μ)
  change tailBase μ+firstRowSum μ = _ at ht
  have hdiv : m ∣ tailBase μ+firstRowSum μ := ht ▸ hm.mul_left _
  have hz := Nat.modEq_zero_iff_dvd.mpr hdiv
  rw [add_comm (firstRowSum μ)]
  exact ⟨fun h => (h.add_right _).symm.trans hz,
    fun h => Nat.ModEq.add_right_cancel' _ (hz.trans h.symm)⟩

private theorem hookResidue_of_coprime_six (m n r u : ℕ) (hn : 0 < n)
    (h6 : n.Coprime 6) (hmn : m ∣ n) (hmu : m ∣ u) : HookResidue m n r u := by
  obtain ⟨a,b,h,hb,hab,_,hM,hR⟩ :=
    exists_local_tail_residues_with_period_class m n r u 0 hn h6 hmn hmu
  have hd := Nat.modEq_zero_iff_dvd.mp ((hM.of_dvd hmn).trans (Nat.modEq_zero_iff_dvd.mpr hmu))
  exact ⟨a,b,h,hb,hab,hM,(tail_residue_iff_firstRowSum hd).mp hR⟩

private theorem hook_width_le_iff (a b h : ℕ) (hb : 1 ≤ b) :
    (hookDiagram b h hb).rowLen 0 ≤ a ↔ b ≤ a := by
  unfold hookDiagram
  rw [rowLen_prependRow]

private theorem hookResidue_of_unit_width (m n r u : ℕ) (hn : 0 < n) (hmn : m ∣ n) (hmu : m ∣ u)
    (hunit : (2*(r+n)-1).Coprime n) : HookResidue m n r u := by
  have : NeZero n := ⟨hn.ne'⟩
  let R := r+n
  let a := 2*R-1
  have ha : 1 ≤ a := by dsimp only [a,R]; omega
  have hA : a+1=2*R := by dsimp only [a]; omega
  have hunitZ : IsUnit (a:ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr hunit
  let L : ZMod n := ((u:ZMod n)-1)*(a:ZMod n)⁻¹
  have hL : 1+(a:ZMod n)*L=(u:ZMod n) := by
    dsimp only [L]
    rw [mul_comm (a:ZMod n),mul_assoc,ZMod.inv_mul_of_unit _ hunitZ,mul_one]
    ring
  let h := L.val+2*n-2
  have hh2 : h+2=L.val+2*n := Nat.sub_add_cancel (by omega)
  have hh : (h:ZMod n)+2=L := by
    have hhCast := congrArg (fun k : ℕ => (k:ZMod n)) hh2
    push_cast at hhCast
    rw [ZMod.natCast_self] at hhCast
    simpa using hhCast
  have hab : (hookDiagram 1 h (by decide)).rowLen 0 ≤ a := (hook_width_le_iff _ _ _ _).mpr ha
  let μ := prependRow a (hookDiagram 1 h (by decide)) hab
  obtain ⟨hM,hS⟩ := prepend_hook_moments a 1 h (by decide) hab
  have hC : subdiagramCount μ=1+a*(h+2) := by
    have he : (subdiagramCount μ:ℤ)=1+(a:ℤ)*((h:ℤ)+2) := by
      norm_num only [Nat.cast_one] at hM
      linarith only [hM]
    exact_mod_cast he
  have hSum : firstRowSum μ=a*R*(h+2) := by
    have hv : (a:ℤ)+1=2*(R:ℤ) := by exact_mod_cast hA
    have he : (firstRowSum μ:ℤ)=(a:ℤ)*(R:ℤ)*((h:ℤ)+2) := by
      norm_num only [Nat.cast_one] at hS
      rw [hv] at hS
      linarith only [hS]
    exact_mod_cast he
  have hCmod : subdiagramCount μ ≡ u [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [hC]
    push_cast
    rwa [hh]
  have hRmod : R ≡ r [MOD m] := by
    dsimp only [R]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hmn).add_left r
  have hu0 : u ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr hmu
  have hmod : (1+a*(h+2)) ≡ 0 [MOD m] := hC ▸ (hCmod.of_dvd hmn).trans hu0
  have hsumMod : firstRowSum μ+r ≡ 0 [MOD m] := by
    rw [hSum]
    have he : a*R*(h+2)+R=(1+a*(h+2))*R := by ring
    exact ((Nat.ModEq.refl _).add hRmod.symm).trans (by rw [he]; simpa using hmod.mul_right R)
  exact ⟨a,1,h,by decide,hab,hCmod,hsumMod⟩

private theorem hookResidue_of_three_exception (r u e f : ℕ) (he : 0 < e) (hef : e ≤ f)
    (hr : r%3=2) (hu : 3^e ∣ u) : HookResidue (3^e) (3^f) r u := by
  let m := (3:ℕ)^e
  let n := (3:ℕ)^f
  have hm : 0 < m := pow_pos (by decide) _
  have hn : 0 < n := pow_pos (by decide) _
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hmn : m ∣ n := pow_dvd_pow _ hef
  obtain ⟨H₀,hunit,hroot⟩ := hook_two_three_root r e he hr
  let H := H₀.val+m
  let L := 1+2*H
  have hH : 0 < H := by dsimp only [H]; omega
  have hHmod : (H:ZMod m)=H₀ := by simp [H]
  have hLm : (L:ZMod m)=1+2*H₀ := by simp [L,hHmod]
  have hLunit : IsUnit (L:ZMod m) := hLm ▸ hunit
  have hLn : IsUnit (L:ZMod n) := by
    have h3 := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three he).mp hLunit
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three (he.trans_le hef)).mpr h3
  let A := ((u:ZMod n)+3*(H:ZMod n))*(L:ZMod n)⁻¹
  have hA : A*(L:ZMod n)=(u:ZMod n)+3*(H:ZMod n) := by
    dsimp only [A]
    rw [mul_assoc,ZMod.inv_mul_of_unit _ hLn,mul_one]
  let a := (A-1).val+2*n
  have ha : 2 ≤ a := by dsimp only [a]; omega
  let h := H-1
  have hh : h+1=H := Nat.sub_add_cancel hH
  have hAmod : (a:ZMod n)+1=A := by simp [a]
  have hab : (hookDiagram 2 h (by decide)).rowLen 0 ≤ a := (hook_width_le_iff _ _ _ _).mpr ha
  let μ := prependRow a (hookDiagram 2 h (by decide)) hab
  obtain ⟨hM,hS⟩ := prepend_hook_moments a 2 h (by decide) hab
  have hHInt : (h:ℤ)+1=(H:ℤ) := by exact_mod_cast hh
  have hC : (subdiagramCount μ:ℤ)+3*(H:ℤ)=((a:ℤ)+1)*(L:ℤ) := by
    norm_num only [Nat.cast_ofNat] at hM
    rw [hHInt] at hM
    dsimp only [L]
    push_cast
    linarith only [hM]
  have hSm : 2*(firstRowSum μ:ℤ)=(a:ℤ)*((a:ℤ)+1)*(L:ℤ)-2*(H:ℤ) := by
    norm_num only [Nat.cast_ofNat] at hS
    rw [hHInt] at hS
    dsimp only [L]
    push_cast
    linarith only [hS]
  have hCmod : subdiagramCount μ ≡ u [MOD n] := by
    have h := congrArg (fun x : ℤ => (x:ZMod n)) hC
    push_cast at h
    rw [hAmod,hA] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_right_cancel h)
  have hC0 : (subdiagramCount μ:ZMod m)=0 := by
    have h := (hCmod.of_dvd hmn).trans (Nat.modEq_zero_iff_dvd.mpr hu)
    simpa only [Nat.cast_zero] using (ZMod.natCast_eq_natCast_iff _ 0 _).mpr h
  have hSmod : (firstRowSum μ:ZMod m)+(r:ZMod m)=0 := by
    have hC' := congrArg (fun x : ℤ => (x:ZMod m)) hC
    have hS' := congrArg (fun x : ℤ => (x:ZMod m)) hSm
    push_cast at hC' hS'
    rw [hC0,zero_add] at hC'
    have hL' : (L:ZMod m)=1+2*(H:ZMod m) := by simp [L]
    rw [← hHmod,← hL'] at hroot
    have h2 : IsUnit (2:ZMod m) := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three he).mpr (by decide)
    apply (h2.mul hLunit).mul_right_inj.mp
    change (2*(L:ZMod m))*((firstRowSum μ:ZMod m)+(r:ZMod m))=(2*(L:ZMod m))*0
    linear_combination (L:ZMod m)*hS'-
      ((a:ZMod m)*(L:ZMod m)+3*(H:ZMod m))*hC'-5*(H:ZMod m)*hL'-hroot
  refine ⟨a,2,h,by decide,hab,hCmod,(ZMod.natCast_eq_natCast_iff _ 0 _).mp ?_⟩
  push_cast
  exact hSmod

private theorem add_mul_modEq_of_dvd (x K j k : ℕ) (h : k ∣ K) : x+j*K ≡ x [MOD k] := by
  have hm : x+K*j ≡ x [MOD K] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl x)
  simpa only [mul_comm j K] using hm.of_dvd h

private theorem hookResidue_modulus_one (n r u : ℕ) (hn : 0 < n) : HookResidue 1 n r u := by
  have hc : (2*(1+n)-1).Coprime n := by
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨1,-2,?_⟩
    rw [show 2*(1+n)-1=2*n+1 by omega]
    push_cast
    ring
  obtain ⟨a,b,h,hb,hab,hM,_⟩ := hookResidue_of_unit_width 1 n 1 u hn (one_dvd _) (one_dvd _) hc
  exact ⟨a,b,h,hb,hab,hM,Nat.modEq_one⟩

private theorem hookResidue_prime_pow (p e f r u : ℕ) (hp : p.Prime)
    (he : 0 < e) (hef : e ≤ f) (hu : p^e ∣ u) : HookResidue (p^e) (p^f) r u := by
  let m := p^e
  let n := p^f
  have hmn : m ∣ n := pow_dvd_pow _ hef
  have hn : 0 < n := pow_pos hp.pos _
  have hpn : p ∣ n := (dvd_pow_self p he.ne').trans hmn
  by_cases hp2 : p=2
  · subst p
    apply hookResidue_of_unit_width m n r u hn hmn hu
    have hodd : ¬ 2 ∣ 2*(r+n)-1 := by omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right f
  by_cases hp3 : p=3
  · subst p
    by_cases hr : r%3=2
    · exact hookResidue_of_three_exception r u e f he hef hr hu
    apply hookResidue_of_unit_width m n r u hn hmn hu
    have hm0 : n%3=0 := Nat.mod_eq_zero_of_dvd hpn
    have hw : ¬ 3 ∣ 2*(r+n)-1 := by omega
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr hw).symm.pow_right f
  have h6 : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (by
    rw [show (6:ℕ)=2*3 by decide,hp.dvd_mul]
    exact not_or.mpr ⟨fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h),
      fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)⟩)
  exact hookResidue_of_coprime_six m n r u hn (h6.pow_left f) hmn hu

set_option maxHeartbeats 600000 in
private theorem hookResidue_modulus (m n r u : ℕ) (hn : 0 < n) (hmn : m ∣ n) (hu : m ∣ u) :
    HookResidue m n r u := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing m with
  | zero => omega
  | one =>
    have hm : m=1 := Nat.dvd_one.mp hmn
    subst m
    exact hookResidue_modulus_one 1 r u hn
  | prime_pow p f hp hf =>
    obtain ⟨e,hef,rfl⟩ := (Nat.dvd_prime_pow hp).mp hmn
    by_cases he : e=0
    · subst e
      exact hookResidue_modulus_one _ r u hn
    · exact hookResidue_prime_pow p e f r u hp (by omega) hef hu
  | coprime s t hs ht hst ihs iht =>
    have hs0 : 0 < s := by omega
    have ht0 : 0 < t := by omega
    have hsdiv := Nat.gcd_dvd_right m s
    have htdiv := Nat.gcd_dvd_right m t
    have hsplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hst).mpr hmn
    obtain ⟨a,b,h,hb,hab,hC,hS⟩ := ihs (m.gcd s) hs0 hsdiv ((Nat.gcd_dvd_left m s).trans hu)
    obtain ⟨a',b',h',hb',hab',hC',hS'⟩ := iht (m.gcd t) ht0 htdiv ((Nat.gcd_dvd_left m t).trans hu)
    let K := hookMomentPrecision s
    let L := hookMomentPrecision t
    have hKL : K.Coprime L := hookMomentPrecision_coprime hst
    have hK : 0 < K := hookMomentPrecision_pos hs0
    have hL : 0 < L := hookMomentPrecision_pos ht0
    let a₀ := Nat.chineseRemainder hKL a a'
    let b₀ := Nat.chineseRemainder hKL b b'
    let h₀ := Nat.chineseRemainder hKL h h'
    let B := b₀.val+K*L
    let A := a₀.val+(B+1)*(K*L)
    let H := h₀.val
    have hQ : 0 < K*L := Nat.mul_pos hK hL
    have hB : 1 ≤ B := by dsimp only [B]; omega
    have hBA : B ≤ A := by
      have he := Nat.le_mul_of_pos_right (B+1) hQ
      dsimp only [A]
      omega
    have hfit := (hook_width_le_iff A B H hB).mpr hBA
    have hsC := prepend_hook_moments_modEq s A B H a b h hs0 hB hb hfit hab
      ((add_mul_modEq_of_dvd _ _ _ _ (dvd_mul_right K L)).trans a₀.property.1)
      (by simpa only [one_mul] using
        (add_mul_modEq_of_dvd b₀.val (K*L) 1 K (dvd_mul_right K L)).trans b₀.property.1)
      h₀.property.1
    have htC := prepend_hook_moments_modEq t A B H a' b' h' ht0 hB hb' hfit hab'
      ((add_mul_modEq_of_dvd _ _ _ _ (dvd_mul_left L K)).trans a₀.property.2)
      (by simpa only [one_mul] using
        (add_mul_modEq_of_dvd b₀.val (K*L) 1 L (dvd_mul_left L K)).trans b₀.property.2)
      h₀.property.2
    refine ⟨A,B,H,hB,hfit,?_,?_⟩
    · exact (Nat.modEq_and_modEq_iff_modEq_mul hst).mp ⟨hsC.1.trans hC,htC.1.trans hC'⟩
    · rw [← hsplit]
      exact (Nat.modEq_and_modEq_iff_modEq_mul (hst.gcd_both m m)).mp
        ⟨(((hsC.2.of_dvd hsdiv).add_right r).trans hS),
         (((htC.2.of_dvd htdiv).add_right r).trans hS')⟩

/-- At every positive modulus, a prescribed residue can be realized by infinitely
many tails with at most one box in every row after the first two. A multiple of
the modulus prescribes their period class modulo any larger multiple. -/
theorem infinite_local_tail_residues_arbitrary_period_class (m n r u : ℕ)
    (hn : 0 < n) (hmn : m ∣ n) (hu : m ∣ u) :
    {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ ≡ u [MOD n] ∧
      tailBase μ ≡ r [MOD m]}.Infinite := by
  intro hf
  obtain ⟨Bound,hBound⟩ := (hf.image fun μ => μ.rowLen 0).bddAbove
  obtain ⟨a,b,h,hb,hab,hC,hS⟩ := hookResidue_modulus m n r u hn hmn hu
  let K := hookMomentPrecision n
  let A := a+(Bound+1)*K
  have hK : 0 < K := hookMomentPrecision_pos hn
  have hlarge : Bound < A := by
    have hh := Nat.le_mul_of_pos_right (Bound+1) hK
    dsimp only [A]
    omega
  have hfit : (hookDiagram b h hb).rowLen 0 ≤ A := hab.trans (Nat.le_add_right _ _)
  let σ := hookDiagram b h hb
  let μ := prependRow A σ hfit
  have hEq := prepend_hook_moments_modEq n A b h a b h hn hb hb hfit hab
    (add_mul_modEq_of_dvd _ _ _ _ dvd_rfl) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  have hM : subdiagramCount μ ≡ u [MOD n] := hEq.1.trans hC
  have hd : m ∣ subdiagramCount μ := Nat.modEq_zero_iff_dvd.mp
    ((hM.of_dvd hmn).trans (Nat.modEq_zero_iff_dvd.mpr hu))
  have hr : tailBase μ ≡ r [MOD m] := (tail_residue_iff_firstRowSum hd).mpr
    (((hEq.2.of_dvd hmn).add_right r).trans hS)
  have hshape := rowLen_two_prepend_hook_le A b h hb hfit
  have hx : μ ∈ {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ ≡ u [MOD n] ∧
      tailBase μ ≡ r [MOD m]} := ⟨hshape,hM,hr⟩
  have hle := hBound (Set.mem_image_of_mem (fun μ => μ.rowLen 0) hx)
  change (prependRow A σ hfit).rowLen 0 ≤ Bound at hle
  rw [rowLen_prependRow] at hle
  omega

/-- A multiple of the smaller modulus can prescribe a period class modulo its square. -/
theorem infinite_local_tail_residues_square_period_class (m r u : ℕ) (hm : 0 < m) (hu : m ∣ u) :
    {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ ≡ u [MOD m^2] ∧
      tailBase μ ≡ r [MOD m]}.Infinite :=
  infinite_local_tail_residues_arbitrary_period_class m (m^2) r u (pow_pos hm _) (dvd_pow_self m (by decide)) hu

end HookLocalResidues


section SummableTailPeriods

private theorem tailFamily_period_finite (S : Set YoungDiagram) (m : ℕ) :
    {μ | μ ∈ S ∧ subdiagramCount μ = m}.Finite :=
  (subdiagramCount_fiber_finite m).subset fun _ h => h.2

private noncomputable def tailFamily_periodWeight (S : Set YoungDiagram) (m : ℕ) : ℝ :=
  (Set.ncard {μ | μ ∈ S ∧ subdiagramCount μ = m} : ℝ) / (m : ℝ)

private theorem exists_avoiding_periods_of_small_weight (S : Set YoungDiagram) (B : Finset ℕ)
    (d r : ℕ) (hd : 0 < d) (hB : ∀ m ∈ B, 0 < m)
    (hweight : ∑ m ∈ B, tailFamily_periodWeight S m < (d:ℝ)⁻¹) :
    ∃ n : ℕ, n ≡ r [MOD d] ∧ ∀ μ ∈ S, subdiagramCount μ ∈ B → ¬ tailMatches μ n := by
  classical
  let L := ∏ m ∈ B, m
  have hL : 0 < L := Finset.prod_pos hB
  let M := d*L
  let candidates := (Finset.range L).image fun k => r%d+d*k
  have hc : candidates.card = L := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hLR : 0 < (L:ℝ) := by exact_mod_cast hL
  let bad (m : ℕ) := (tailFamily_period_finite S m).toFinset.biUnion fun μ =>
    (Finset.range M).filter fun n => n % m = tailBase μ % m
  have hb (m : ℕ) (hm : m ∈ B) :
      ((bad m).card : ℝ) ≤ (M : ℝ) * tailFamily_periodWeight S m := by
    have hdiv : m ∣ M := (Finset.dvd_prod_of_mem id hm).mul_left d
    let Sₘ := (tailFamily_period_finite S m).toFinset
    have hcard : (bad m).card ≤ Sₘ.card * (M / m) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun μ _ => card_range_filtered_residue M m _ (hB m hm) hdiv)
    have hmp : (m : ℝ) ≠ 0 := by exact_mod_cast (hB m hm).ne'
    calc
      _ ≤ ((Sₘ.card * (M / m) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = _ := by
        rw [Nat.cast_mul, Nat.cast_div hdiv hmp, tailFamily_periodWeight,
          Set.ncard_eq_toFinset_card _ (tailFamily_period_finite S m)]
        change (Sₘ.card : ℝ) * ((M : ℝ) / (m : ℝ)) = (M : ℝ) * ((Sₘ.card : ℝ) / (m : ℝ))
        ring
  have hlt : ((B.biUnion bad).card : ℝ) < (L : ℝ) := calc
    _ ≤ ∑ m ∈ B, ((bad m).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ m ∈ B, (M : ℝ) * tailFamily_periodWeight S m := Finset.sum_le_sum hb
    _ < _ := by
      rw [← Finset.mul_sum]
      have hMR : 0 < (M:ℝ) := by dsimp only [M]; push_cast; exact mul_pos hdR hLR
      have he : (M:ℝ)*(d:ℝ)⁻¹ = (L:ℝ) := by
        dsimp only [M]
        push_cast
        field_simp
      rw [← he]
      exact mul_lt_mul_of_pos_left hweight hMR
  have hlt' : (B.biUnion bad).card < candidates.card := by
    rw [hc]
    exact_mod_cast hlt
  obtain ⟨n, hn, havoid⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
  have hk' : k < L := Finset.mem_range.mp hk
  have hn' : r%d+d*k < M := by
    have he := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hk')
    have hh := Nat.mod_lt r hd
    dsimp only [M]
    rw [Nat.mul_succ] at he
    omega
  have hres : r%d+d*k ≡ r [MOD d] := by
    simp [Nat.ModEq,Nat.add_mod]
  refine ⟨_, hres, fun μ hμ hm he => havoid (Finset.mem_biUnion.mpr ⟨_, hm, ?_⟩)⟩
  exact Finset.mem_biUnion.mpr ⟨μ, (tailFamily_period_finite S _).mem_toFinset.mpr ⟨hμ, rfl⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn', he.symm⟩⟩

open Filter in
/-- If the total reciprocal-period weight of a family is summable, some
compatible profile has only finitely many full-period matches in that family. -/
theorem exists_profile_finitely_many_matches_of_summable_periods_with_residue (S : Set YoungDiagram)
    (d r : ℕ) (hd : 0 < d)
    (hs : Summable fun m : ℕ => (Set.ncard {μ | μ ∈ S ∧ subdiagramCount μ = m} : ℝ) / (m : ℝ)) :
    ∃ R : ResidueProfile, R.value d = r%d ∧ {μ | μ ∈ S ∧ profileMatches R μ}.Finite := by
  classical
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨A, hA⟩ := summable_iff_vanishing_norm.mp
    (show Summable (tailFamily_periodWeight S) from hs) (d:ℝ)⁻¹ (inv_pos.mpr hdR)
  let avoid (B : Finset ℕ) : Set ℕ :=
    {n | n ≡ r [MOD d] ∧ ∀ μ ∈ S, subdiagramCount μ ∈ B → subdiagramCount μ ∉ A → ¬ tailMatches μ n}
  let f (B : Finset ℕ) : Filter ℕ := Filter.principal (avoid B)
  have hfinite (B : Finset ℕ) : (avoid B).Nonempty := by
    let B' := B.filter fun m => 0 < m ∧ m ∉ A
    have hB' (m : ℕ) (hm : m ∈ B') : 0 < m := (Finset.mem_filter.mp hm).2.1
    have hdis : Disjoint B' A := Finset.disjoint_left.mpr fun m hm => (Finset.mem_filter.mp hm).2.2
    have hw : ∑ m ∈ B', tailFamily_periodWeight S m < (d:ℝ)⁻¹ := by
      have hu := hA B' hdis
      rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => by
        unfold tailFamily_periodWeight; positivity)] at hu
    obtain ⟨n, hres, hn⟩ := exists_avoiding_periods_of_small_weight S B' d r hd hB' hw
    exact ⟨n, hres, fun μ hμ hB hA => hn μ hμ (Finset.mem_filter.mpr ⟨hB, count_pos μ, hA⟩)⟩
  have hm {B B' : Finset ℕ} (hsub : B ⊆ B') : f B' ≤ f B :=
    Filter.principal_mono.mpr fun _ hn => ⟨hn.1, fun μ hμ hb ha => hn.2 μ hμ (hsub hb) ha⟩
  have hdir : Directed (· ≥ ·) f := fun B B' => ⟨B ∪ B', hm Finset.subset_union_left,
    hm Finset.subset_union_right⟩
  have : NeBot (⨅ B, f B) := Filter.iInf_neBot_of_directed' hdir
    (fun B => Filter.principal_neBot_iff.mpr (hfinite B))
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (⨅ B, f B)
  obtain ⟨R, hR⟩ := exists_profile_eventually U
  have hprefix : R.value d = r%d := by
    have hv : ∀ᶠ n in (U : Filter ℕ), n ∈ avoid ∅ :=
      Filter.le_principal_iff.mp (hU.trans (iInf_le f ∅))
    obtain ⟨n,hn,he⟩ := (hv.and (hR d hd)).exists
    exact he.symm.trans hn.1
  refine ⟨R, hprefix, (A.finite_toSet.biUnion (fun m _ => subdiagramCount_fiber_finite m)).subset ?_⟩
  rintro μ ⟨hμ, hmatch⟩
  refine Set.mem_iUnion₂.mpr ⟨subdiagramCount μ, ?_, rfl⟩
  by_contra ha
  have hev : ∀ᶠ n in (U : Filter ℕ), n ∈ avoid {subdiagramCount μ} :=
    Filter.le_principal_iff.mp (hU.trans (iInf_le f {subdiagramCount μ}))
  obtain ⟨n, hno, hval⟩ := (hev.and (hR _ (count_pos μ))).exists
  exact hno.2 μ hμ (Finset.mem_singleton_self _) ha (hmatch.trans hval.symm)

/-- If a family has summable reciprocal-period weight, some compatible profile
has only finitely many full-period matches in that family. -/
theorem exists_profile_finitely_many_matches_of_summable_periods (S : Set YoungDiagram)
    (hs : Summable fun m : ℕ => (Set.ncard {μ | μ ∈ S ∧ subdiagramCount μ = m} : ℝ)/(m:ℝ)) :
    ∃ R : ResidueProfile, {μ | μ ∈ S ∧ profileMatches R μ}.Finite := by
  obtain ⟨R, _, hR⟩ := exists_profile_finitely_many_matches_of_summable_periods_with_residue
    S 1 0 (by decide) hs
  exact ⟨R,hR⟩

end SummableTailPeriods

@[ext] private structure HookFactorPair (m : ℕ) where
  b : ℕ
  x : ℕ
  y : ℕ
  hb : 0 < b
  hx : b ≤ x
  hy : b ≤ y
  product : x*y+b+1=2*m

private theorem hookFactorPair_finite_and_card_le (m K : ℕ) (hsize : 2*m≤K^4) :
    Finite (HookFactorPair m) ∧ Nat.card (HookFactorPair m) ≤ 4*(K+1)*(K^2+1) := by
  let q (s : HookFactorPair m) := min s.x s.y
  have hqpos (s) : 0 < q s := s.hb.trans_le (le_min s.hx s.hy)
  have hq2 (s) : q s ≤ K^2 := by
    have h : q s*q s≤s.x*s.y := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    have h' : q s*q s≤K^2*(K^2) := by
      have hp := s.product
      rw [← pow_two (K^2), ← pow_mul]
      exact h.trans (show s.x*s.y ≤ K^4 by omega)
    by_contra! hh
    have hsmall := Nat.mul_le_mul_left (K^2) hh.le
    have hbig := Nat.mul_lt_mul_of_pos_right hh (hqpos s)
    exact (not_lt_of_ge h') (hsmall.trans_lt hbig)
  have hb2 (s : HookFactorPair m) : s.b ≤ K^2 := (le_min s.hx s.hy).trans (hq2 s)
  have hquot (s : HookFactorPair m) (h : ¬q s≤K) : s.b/q s≤K := by
    apply Nat.div_le_of_le_mul
    exact (hb2 s).trans (by
      simpa only [pow_two, mul_comm K (q s)] using Nat.mul_le_mul_left K (show K ≤ q s by omega))
  have hbmod (s) : s.b+1 ≡ 2*m [MOD q s] := by
    have hd : q s ∣ s.x*s.y := by
      dsimp only [q]
      rcases le_total s.x s.y with h | h
      · rw [min_eq_left h]
        exact dvd_mul_right _ _
      · rw [min_eq_right h]
        exact dvd_mul_left _ _
    rw [← s.product]
    have he := (Nat.modEq_zero_iff_dvd.mpr hd).add_right (s.b+1)
    simpa only [add_assoc,zero_add] using he.symm
  let f (s : HookFactorPair m) : Bool ×
      ((Fin (K+1) × Fin (K^2+1)) ⊕ (Fin (K+1) × Fin (K^2+1))) :=
    (decide (s.x≤s.y), if hs : q s≤K then
       Sum.inl (⟨q s,by omega⟩,⟨s.b,by have := hb2 s; omega⟩)
     else Sum.inr (⟨s.b/q s,by have := hquot s hs; omega⟩,⟨q s,by have := hq2 s; omega⟩))
  have hF : Function.Injective f := by
    intro s t h
    have he := congrArg Prod.snd h
    have horder := congrArg Prod.fst h
    change decide (s.x≤s.y) = decide (t.x≤t.y) at horder
    have hqB : q s=q t ∧ s.b=t.b := by
      by_cases hs : q s≤K <;> by_cases ht : q t≤K
      · simp [f,hs,ht,Fin.ext_iff] at he
        exact he
      · simp [f,hs,ht] at he
      · simp [f,hs,ht] at he
      · simp [f,hs,ht,Fin.ext_iff] at he
        obtain ⟨hdiv,hqeq⟩ := he
        have hmod : s.b+1 ≡ t.b+1 [MOD q s] :=
          (hbmod s).trans (hqeq.symm ▸ (hbmod t).symm)
        have hbm := Nat.ModEq.add_right_cancel' 1 hmod
        have hsd := Nat.mod_add_div s.b (q s)
        have htd := Nat.mod_add_div t.b (q s)
        rw [← hqeq] at hdiv
        change s.b % q s=t.b % q s at hbm
        rw [hdiv,hbm] at hsd
        exact ⟨hqeq,hsd.symm.trans htd⟩
    obtain ⟨hqeq,hbeq⟩ := hqB
    have hprod : s.x*s.y=t.x*t.y := by
      have hs := s.product
      have ht := t.product
      omega
    apply HookFactorPair.ext hbeq
    by_cases hx : s.x≤s.y
    · have hx' : t.x≤t.y := by simpa [hx] using horder.symm
      have hX : s.x=t.x := by simpa only [q,min_eq_left hx,min_eq_left hx'] using hqeq
      exact hX
    · have hx' : ¬ t.x≤t.y := by simpa [hx] using horder
      have hY : s.y=t.y := by
        simpa only [q,min_eq_right (by omega : s.y≤s.x),min_eq_right (by omega : t.y≤t.x)] using hqeq
      rw [hY] at hprod
      exact Nat.eq_of_mul_eq_mul_right (t.hb.trans_le t.hy) hprod
    by_cases hx : s.x≤s.y
    · have hx' : t.x≤t.y := by simpa [hx] using horder.symm
      have hX : s.x=t.x := by simpa only [q,min_eq_left hx,min_eq_left hx'] using hqeq
      rw [hX] at hprod
      exact Nat.eq_of_mul_eq_mul_left (t.hb.trans_le t.hx) hprod
    · have hx' : ¬ t.x≤t.y := by simpa [hx] using horder
      simpa only [q,min_eq_right (by omega : s.y≤s.x),min_eq_right (by omega : t.y≤t.x)] using hqeq
  refine ⟨Finite.of_injective f hF, ?_⟩
  calc
    _ ≤ _ := Nat.card_le_card_of_injective f hF
    _ = _ := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_sum,
        Fintype.card_bool,Fintype.card_fin]
      ring

section TwoRowsOverColumnCount

private theorem rowLen_dropFirstRow_eq (μ : YoungDiagram) (i : ℕ) :
    (dropFirstRow μ).rowLen i = μ.rowLen (i+1) := by
  apply eq_of_lt_iff_lt
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_dropFirstRow, YoungDiagram.mem_iff_lt_rowLen]

private theorem exists_twoRows_over_column {μ : YoungDiagram} (hshape : μ.rowLen 2 ≤ 1)
    (hb : 0 < μ.rowLen 1) :
    ∃ a b h : ℕ, ∃ hb' : 1 ≤ b, ∃ hab : (hookDiagram b h hb').rowLen 0 ≤ a,
      μ = prependRow a (hookDiagram b h hb') hab := by
  let ν := dropFirstRow μ
  let σ := dropFirstRow ν
  have hσ : σ.rowLen 0 ≤ 1 := by
    dsimp only [σ,ν]
    rw [rowLen_dropFirstRow_eq,rowLen_dropFirstRow_eq]
    exact hshape
  have hcol : σ = oneColumn (σ.colLen 0) :=
    (capWidth_eq_self hσ).symm.trans (capWidth_one_eq_oneColumn σ)
  let a := μ.rowLen 0
  let b := ν.rowLen 0
  let h := σ.colLen 0
  have hb' : 1 ≤ b := by dsimp only [b,ν]; rw [rowLen_dropFirstRow_eq]; exact hb
  have hν : hookDiagram b h hb' = ν := by
    unfold hookDiagram
    exact prependRow_congr ((oneColumn_width_le h).trans hb') (dropFirstRow_fits ν) hcol.symm rfl |>.trans
      (prepend_dropFirstRow rfl (dropFirstRow_fits ν))
  have hfit : (hookDiagram b h hb').rowLen 0 ≤ a := hν.symm ▸ dropFirstRow_fits μ
  refine ⟨a,b,h,hb',hfit,?_⟩
  exact ((prependRow_congr hfit (dropFirstRow_fits μ) hν rfl).trans
    (prepend_dropFirstRow rfl (dropFirstRow_fits μ))).symm

private theorem hookFactorPair_of_shape (m a b h : ℕ) (hb : 1 ≤ b)
    (hab : (hookDiagram b h hb).rowLen 0 ≤ a)
    (hm : subdiagramCount (prependRow a (hookDiagram b h hb) hab) = m) :
    0 < b ∧ b ≤ 2*a-b+1 ∧ b ≤ 1+b*(h+1) ∧
      (2*a-b+1)*(1+b*(h+1))+b+1=2*m := by
  have hba : b ≤ a := (hook_width_le_iff _ _ _ _).mp hab
  have hHz : 1 ≤ h+1 := by omega
  have hh := Nat.mul_le_mul_left b hHz
  refine ⟨hb,by omega,by omega,?_⟩
  have he := (prepend_hook_moments a b h hb hab).1
  rw [hm] at he
  apply Int.ofNat_inj.mp
  push_cast [show b ≤ 2*a by omega]
  linear_combination -he

private theorem ncard_twoRows_over_column_positive_second (m K : ℕ) (hsize : 2*m≤K^4) :
    Set.ncard {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ 0 < μ.rowLen 1 ∧ subdiagramCount μ=m}
      ≤ 4*(K+1)*(K^2+1) := by
  classical
  let S := {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ 0 < μ.rowLen 1 ∧ subdiagramCount μ=m}
  have hs (μ : S) : ∃ a b h : ℕ, ∃ hb : 1 ≤ b, ∃ hab : (hookDiagram b h hb).rowLen 0 ≤ a,
      (μ : YoungDiagram) = prependRow a (hookDiagram b h hb) hab :=
    exists_twoRows_over_column μ.property.1 μ.property.2.1
  choose a b h hb hab he using hs
  have hcount (μ : S) : subdiagramCount (prependRow (a μ) (hookDiagram (b μ) (h μ) (hb μ)) (hab μ))=m :=
    he μ ▸ μ.property.2.2
  let f (μ : S) : HookFactorPair m :=
    let hh := hookFactorPair_of_shape m (a μ) (b μ) (h μ) (hb μ) (hab μ) (hcount μ)
    ⟨b μ,2*a μ-b μ+1,1+b μ*(h μ+1),hh.1,hh.2.1,hh.2.2.1,hh.2.2.2⟩
  have hf : Function.Injective f := by
    intro μ ν hEq
    have hB : b μ=b ν := congrArg HookFactorPair.b hEq
    have hX : 2*a μ-b μ+1=2*a ν-b ν+1 := congrArg HookFactorPair.x hEq
    have hY : 1+b μ*(h μ+1)=1+b ν*(h ν+1) := congrArg HookFactorPair.y hEq
    have hleμ := (hook_width_le_iff _ _ _ _).mp (hab μ)
    have hleν := (hook_width_le_iff _ _ _ _).mp (hab ν)
    have hA : a μ=a ν := by omega
    have hH : h μ=h ν := by
      rw [hB] at hY
      have hh := Nat.eq_of_mul_eq_mul_left (hb ν) (Nat.add_left_cancel hY)
      omega
    apply Subtype.ext
    rw [he μ,he ν]
    have hcongr {b₁ b₂ h₁ h₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
        (hB : b₁=b₂) (hH : h₁=h₂) : hookDiagram b₁ h₁ hb₁ = hookDiagram b₂ h₂ hb₂ := by
      subst b₂
      subst h₂
      rfl
    exact prependRow_congr _ _ (hcongr (hb μ) (hb ν) hB hH) hA
  obtain ⟨hFinite,hbound⟩ := hookFactorPair_finite_and_card_le m K hsize
  let : Finite (HookFactorPair m) := hFinite
  simpa only [Nat.card_coe_set_eq] using (Nat.card_le_card_of_injective f hf).trans hbound

private theorem eq_single_row_of_second_zero {μ : YoungDiagram} (h : μ.rowLen 1 = 0) :
    μ = fromRows [μ.rowLen 0] := by
  have hz : (dropFirstRow μ).rowLen 0 = 0 := (rowLen_dropFirstRow_eq μ 0).trans h
  have hbot : dropFirstRow μ = ⊥ := by
    rw [← capWidth_eq_self hz.le]
    apply SetLike.ext
    rintro ⟨i,j⟩
    simp
  have he : prependRow (μ.rowLen 0) (dropFirstRow μ) (dropFirstRow_fits μ)=μ :=
    prepend_dropFirstRow rfl _
  have he' : fromRows [μ.rowLen 0] = prependRow (μ.rowLen 0) ⊥ (by simp) := by
    change prependRow _ (capWidth _ (⊥ : YoungDiagram)) _ = _
    exact prependRow_congr _ _ (capWidth_eq_self (by simp)) rfl
  exact he.symm.trans ((prependRow_congr _ _ hbot rfl).trans he'.symm)

/-- The number of diagrams with at most one box in each row after the first
two and period `m` is bounded by a constant times `m^(3/4)`. -/
theorem ncard_twoRows_over_column_le (m K : ℕ) (hsize : 2*m≤K^4) :
    Set.ncard {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ=m}
      ≤ 4*(K+1)*(K^2+1)+1 := by
  let S := {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ 0 < μ.rowLen 1 ∧ subdiagramCount μ=m}
  let T : Set YoungDiagram := {fromRows [m-1]}
  have hs : S.Finite := (subdiagramCount_fiber_finite m).subset fun _ h => h.2.2
  have ht : T.Finite := Set.finite_singleton _
  have hsub : {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ=m} ⊆ S ∪ T := by
    rintro μ ⟨hshape, hm⟩
    by_cases hb : 0 < μ.rowLen 1
    · exact Or.inl ⟨hshape,hb,hm⟩
    · have he := eq_single_row_of_second_zero (by omega : μ.rowLen 1=0)
      have hc := count_single_row (μ.rowLen 0)
      rw [← he,hm] at hc
      exact Or.inr (Set.mem_singleton_iff.mpr (he.trans (by rw [show m-1=μ.rowLen 0 by omega])))
  refine (Set.ncard_le_ncard hsub (hs.union ht)).trans ?_
  refine (Set.ncard_union_le _ _).trans ?_
  exact Nat.add_le_add (ncard_twoRows_over_column_positive_second m K hsize) (by simp [T])

end TwoRowsOverColumnCount

section FinitelyManyPrimes

private theorem summable_finite_product_of_nonneg (d : ℕ) (g : Fin d → ℕ → ℝ)
    (hg₀ : ∀ i n, 0 ≤ g i n) (hg : ∀ i, Summable (g i)) :
    Summable fun e : Fin d → ℕ => ∏ i, g i (e i) := by
  induction d with
  | zero =>
    have : Subsingleton (Fin 0 → ℕ) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ d ih =>
    let t : (ℕ × (Fin d → ℕ)) ≃ (Fin (d+1) → ℕ) := Fin.consEquiv fun _ => ℕ
    let F (e : Fin d → ℕ) := ∏ i, g i.succ (e i)
    have hF : Summable F := ih (fun i => g i.succ) (fun i => hg₀ i.succ) (fun i => hg i.succ)
    have h : Summable fun p : ℕ × (Fin d → ℕ) => g 0 p.1 * F p.2 := by
      apply (summable_prod_of_nonneg (fun p => mul_nonneg (hg₀ 0 p.1)
        (Finset.prod_nonneg fun i _ => hg₀ i.succ _))).mpr
      refine ⟨fun n => hF.mul_left (g 0 n), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hg 0).mul_right _
    apply t.summable_iff.mp
    convert h using 1
    funext p
    rw [Function.comp_apply,Fin.prod_univ_succ]
    rfl

private theorem summable_rpow_on_prime_support (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (s : ℝ) (hs : s < 0) :
    Summable (({m : ℕ | 0 < m ∧ m.primeFactors ⊆ P} : Set ℕ).indicator fun m => (m:ℝ)^s) := by
  classical
  let U := {m : ℕ | 0 < m ∧ m.primeFactors ⊆ P}
  let e : Fin (Fintype.card (↑P : Type)) ≃ (↑P : Type) := (Fintype.equivFin _).symm
  let p (i : Fin (Fintype.card (↑P : Type))) := (e i : ℕ)
  let a (m : U) (i : Fin (Fintype.card (↑P : Type))) := (m:ℕ).factorization (p i)
  have hprod (m : U) : ∏ i, (p i)^(a m i) = (m:ℕ) := by
    have he : (∏ q ∈ (m:ℕ).primeFactors, q ^ (m:ℕ).factorization q) =
        ∏ q ∈ P, q ^ (m:ℕ).factorization q := by
      apply Finset.prod_subset m.property.2
      intro q _ hq
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
      rw [hq,pow_zero]
    have hfact := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt m.property.1)
    change (∏ q ∈ (m:ℕ).factorization.support, q ^ (m:ℕ).factorization q) = (m:ℕ) at hfact
    rw [Nat.support_factorization,he] at hfact
    have hcast : (∏ i, (p i)^(a m i)) = ∏ q : (↑P : Type), (q:ℕ) ^ (m:ℕ).factorization q :=
      Fintype.prod_equiv e _ _ fun _ => rfl
    exact hcast.trans ((Finset.prod_attach P _).trans hfact)
  have hinj : Function.Injective a := by
    intro m n h
    apply Subtype.ext
    rw [← hprod m, ← hprod n,h]
  let c (i : Fin (Fintype.card (↑P : Type))) := ((p i:ℕ):ℝ)^s
  have hc₀ (i : Fin (Fintype.card (↑P : Type))) : 0 ≤ c i := by dsimp [c]; positivity
  have hc₁ (i : Fin (Fintype.card (↑P : Type))) : c i < 1 := by
    have h := (hP (p i) (e i).property).one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h) hs
  have H := (summable_finite_product_of_nonneg _ (fun i n => (c i)^n)
    (fun i n => pow_nonneg (hc₀ i) n)
    (fun i => summable_geometric_of_lt_one (hc₀ i) (hc₁ i))).comp_injective hinj
  apply summable_subtype_iff_indicator.mp
  refine H.congr fun m => ?_
  change (∏ i, (((p i:ℕ):ℝ)^s)^(a m i)) = ((m:ℕ):ℝ)^s
  calc
    _ = ∏ i, (((p i:ℕ):ℝ)^(a m i))^s := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Real.rpow_mul_natCast (by positivity),mul_comm s,Real.rpow_natCast_mul (by positivity)]
    _ = (∏ i, ((p i:ℕ):ℝ)^(a m i))^s := Real.finsetProd_rpow _ _ (fun i _ => by positivity) _
    _ = _ := by
      have h := congrArg (fun n : ℕ => (n:ℝ)) (hprod m)
      push_cast at h
      rw [h]

private theorem twoRows_over_column_period_weight_le (m : ℕ) (hm : 0 < m) :
    (Set.ncard {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ=m} : ℝ) / (m:ℝ)
      ≤ 341 * (m:ℝ)^(-1/4:ℝ) := by
  let u : ℝ := (m:ℝ)^(1/4:ℝ)
  let K : ℕ := 2 * ⌈u⌉₊
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hu : 1 ≤ u := by
    dsimp only [u]
    exact Real.one_le_rpow hm1 (by norm_num)
  have hu4 : u^4=(m:ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_mul_natCast hmR.le]
    norm_num
  have hKL : 2*u ≤ (K:ℝ) := by
    dsimp only [K]
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil u) (by norm_num)
  have hKU : (K:ℝ) ≤ 4*u := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ u by linarith)
    dsimp only [K]
    push_cast
    linarith
  have hsizeR : (2:ℝ)*(m:ℝ) ≤ (K:ℝ)^4 := calc
    _ ≤ (2*u)^4 := by rw [mul_pow,hu4]; linarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hKL 4
  have hsize : 2*m≤K^4 := by exact_mod_cast hsizeR
  have hcard := ncard_twoRows_over_column_le m K hsize
  have h₁ : (K:ℝ)+1≤5*u := by linarith
  have h₂ : (K:ℝ)^2+1≤17*u^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (K:ℝ) by positivity) hKU 2
    have hh : (1:ℝ) ≤ u^2 := by
      calc
        1 = 1*1 := by ring
        _ ≤ u*u := mul_le_mul hu hu (by norm_num) (by linarith)
        _ = _ := by ring
    nlinarith only [h,hh]
  have h₃ : (1:ℝ)≤u^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hu 3
  have hC : (Set.ncard {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ subdiagramCount μ=m} : ℝ)
      ≤ 341*u^3 := calc
    _ ≤ (4:ℝ)*((K:ℝ)+1)*((K:ℝ)^2+1)+1 := by exact_mod_cast hcard
    _ ≤ 4*(5*u)*(17*u^2)+1 := by gcongr
    _ ≤ _ := by nlinarith only [h₃]
  calc
    _ ≤ 341*u^3/(m:ℝ) := div_le_div_of_nonneg_right hC hmR.le
    _ = 341*((m:ℝ)^(3/4:ℝ)/(m:ℝ)^(1:ℝ)) := by
      rw [Real.rpow_one, mul_div_assoc]
      dsimp only [u]
      rw [← Real.rpow_mul_natCast hmR.le]
      norm_num
    _ = _ := by rw [← Real.rpow_sub hmR]; norm_num

private theorem tailFamily_periodWeight_nonneg (S : Set YoungDiagram) (m : ℕ) :
    0 ≤ tailFamily_periodWeight S m := by unfold tailFamily_periodWeight; positivity

private theorem summable_smooth_restricted_family (Q : Set YoungDiagram)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (C s : ℝ) (hs : s<0)
    (hC : ∀ m : ℕ, 0 < m → tailFamily_periodWeight Q m ≤ C*(m:ℝ)^s) :
    Summable (tailFamily_periodWeight {μ | μ ∈ Q ∧ (subdiagramCount μ).primeFactors ⊆ P}) := by
  classical
  let U : Set ℕ := {m | 0 < m ∧ m.primeFactors ⊆ P}
  let S : Set YoungDiagram := {μ | μ ∈ Q ∧ (subdiagramCount μ).primeFactors ⊆ P}
  have hg := (summable_rpow_on_prime_support P hP s hs).mul_left C
  refine hg.of_nonneg_of_le (tailFamily_periodWeight_nonneg S) fun m => ?_
  by_cases hm : m ∈ U
  · rw [Set.indicator_of_mem hm]
    refine le_trans ?_ (hC m hm.1)
    unfold tailFamily_periodWeight
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Set.ncard_le_ncard
      (show {μ | μ ∈ S ∧ subdiagramCount μ = m} ⊆
        {μ | μ ∈ Q ∧ subdiagramCount μ = m} from fun _ h => ⟨h.1.1,h.2⟩)
      (tailFamily_period_finite Q m)
  · rw [Set.indicator_of_notMem hm,mul_zero,tailFamily_periodWeight]
    have he : {μ | μ ∈ S ∧ subdiagramCount μ = m} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro μ ⟨hS,he⟩
      exact hm ⟨he ▸ count_pos μ,he ▸ hS.2⟩
    rw [he,Set.ncard_empty,Nat.cast_zero,zero_div]

/-- For every fixed finite set of primes, some compatible profile has only
finitely many full-period matches among tails with at most one box in each row
after the first two and all prime divisors of the period in that set. -/
theorem exists_profile_finitely_many_twoRows_over_column_smooth_matches
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ R : ResidueProfile,
      {μ : YoungDiagram | μ.rowLen 2 ≤ 1 ∧ (subdiagramCount μ).primeFactors ⊆ P ∧
        profileMatches R μ}.Finite := by
  simpa only [Set.mem_ofPred_eq, and_assoc] using
    exists_profile_finitely_many_matches_of_summable_periods _
    (summable_smooth_restricted_family {μ | μ.rowLen 2 ≤ 1} P hP 341 (-1/4) (by norm_num)
      twoRows_over_column_period_weight_le)

end FinitelyManyPrimes

section MixedMoment

private theorem mixedMoment_colLen_prependRow (σ : YoungDiagram) {w : ℕ}
    (hw : σ.rowLen 0 ≤ w) (hpos : 0 < w) :
    (prependRow w σ hw).colLen 0 = σ.colLen 0 + 1 := by
  let H := (prependRow w σ hw).colLen 0
  have hcut (j : ℕ) : j + 1 < H ↔ j < σ.colLen 0 := by
    rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen]
    exact mem_prependRow_succ
  have hH : 0 < H := YoungDiagram.mem_iff_lt_colLen.mp (mem_prependRow_zero.mpr hpos)
  apply le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact (lt_irrefl _) ((hcut (σ.colLen 0)).mp h)
  · apply Nat.le_of_not_gt
    intro h
    have hh : H-1 < σ.colLen 0 := by omega
    have hlt := (hcut (H-1)).mpr hh
    omega

private theorem mixedMoment_bot_of_rowLen_zero {ν : YoungDiagram} (h : ν.rowLen 0 = 0) : ν = ⊥ := by
  apply le_antisymm _ bot_le
  rintro ⟨i,j⟩ hm
  have hi := YoungDiagram.mem_iff_lt_rowLen.mp (ν.up_left_mem (Nat.zero_le i) le_rfl hm)
  omega

private theorem mixedMoment_colLen_prependRow_add (σ : YoungDiagram) {w : ℕ}
    (hw : σ.rowLen 0 ≤ w) :
    (prependRow w σ hw).colLen 0 + (if w = 0 then 1 else 0) = σ.colLen 0 + 1 := by
  by_cases h : w = 0
  · subst w
    have hb : σ = ⊥ := mixedMoment_bot_of_rowLen_zero (Nat.eq_zero_of_le_zero hw)
    have hy : prependRow 0 σ hw = ⊥ := mixedMoment_bot_of_rowLen_zero (rowLen_prependRow _ _)
    rw [hy, hb, if_pos rfl]
  · rw [if_neg h, add_zero, mixedMoment_colLen_prependRow σ hw (Nat.pos_of_ne_zero h)]

private theorem firstRowSum_transpose (μ : YoungDiagram) :
    firstRowSum μ.transpose = ∑ ν ∈ subdiagramFinset μ, ν.colLen 0 := by
  classical
  let : Fintype (Set.Iic μ.transpose) := (subdiagrams_finite _).fintype
  let : Fintype (Set.Iic μ) := (subdiagrams_finite _).fintype
  unfold firstRowSum
  calc
    _ = ∑ ν : Set.Iic μ.transpose, ν.val.rowLen 0 :=
      Finset.sum_subtype _ (fun _ => mem_subdiagramFinset) _
    _ = ∑ ν : Set.Iic μ, ν.val.colLen 0 := by
      apply Fintype.sum_equiv (subdiagramsTransposeEquiv μ)
      intro ν
      simp [subdiagramsTransposeEquiv]
    _ = _ := (Finset.sum_subtype (subdiagramFinset μ) (fun _ => mem_subdiagramFinset)
      (fun ν : YoungDiagram => ν.colLen 0)).symm

private theorem firstRowSum_transpose_prependRow_add_one (σ : YoungDiagram) {w : ℕ} (hw : σ.rowLen 0 ≤ w) :
    firstRowSum (prependRow w σ hw).transpose + 1 =
      ∑ ν ∈ subdiagramFinset σ, (w + 1 - ν.rowLen 0) * (ν.colLen 0 + 1) := by
  classical
  let μ := prependRow w σ hw
  let capSub (k : Fin (w + 1)) := Set.Iic (capWidth k.val σ)
  let : Fintype (Set.Iic μ) := (subdiagrams_finite _).fintype
  let (k : Fin (w + 1)) : Fintype (capSub k) := (subdiagrams_finite _).fintype
  let f (ν : Set.Iic μ) := ν.val.colLen 0 + if ν.val.rowLen 0 = 0 then 1 else 0
  let g (p : Σ k, capSub k) := p.2.val.colLen 0 + 1
  change firstRowSum μ.transpose + 1 = _
  have hone : (∑ ν ∈ subdiagramFinset μ, if ν.rowLen 0 = 0 then 1 else 0) = 1 := by
    rw [← Finset.sum_filter]
    have he : (subdiagramFinset μ).filter (fun ν => ν.rowLen 0 = 0) = {⊥} := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => mixedMoment_bot_of_rowLen_zero h.2, fun h => by subst ν; simp⟩
    rw [he, Finset.sum_singleton]
  calc
    _ = ∑ ν : Set.Iic μ, f ν := by
      rw [firstRowSum_transpose, ← hone, ← Finset.sum_add_distrib]
      exact Finset.sum_subtype _ (fun _ => mem_subdiagramFinset) _
    _ = ∑ p : Σ k, capSub k, g p := by
      refine (Fintype.sum_equiv (subdiagrams_prependRow_equiv σ hw).symm g f ?_).symm
      intro p
      let hp := (le_capWidth_iff.mp p.2.property).2
      change p.2.val.colLen 0 + 1 =
        (prependRow p.1.val p.2.val hp).colLen 0 +
          if (prependRow p.1.val p.2.val hp).rowLen 0 = 0 then 1 else 0
      simpa only [rowLen_prependRow] using (mixedMoment_colLen_prependRow_add p.2.val hp).symm
    _ = ∑ k ∈ Finset.range (w+1), ∑ ν ∈ subdiagramFinset (capWidth k σ), (ν.colLen 0 + 1) := by
      rw [Fintype.sum_sigma g, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      exact (Finset.sum_subtype (subdiagramFinset (capWidth k σ))
        (fun _ => mem_subdiagramFinset) (fun ν : YoungDiagram => ν.colLen 0 + 1)).symm
    _ = ∑ k ∈ Finset.range (w+1), ∑ ν ∈ subdiagramFinset σ,
          if ν.rowLen 0 ≤ k then ν.colLen 0 + 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [subdiagramFinset_capWidth, Finset.sum_filter]
    _ = ∑ ν ∈ subdiagramFinset σ, ∑ k ∈ Finset.range (w+1),
          if ν.rowLen 0 ≤ k then ν.colLen 0 + 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ν _
      rw [← Finset.sum_filter]
      have he : (Finset.range (w+1)).filter (ν.rowLen 0 ≤ ·) = Finset.Ico (ν.rowLen 0) (w+1) := by
        ext k
        simp [and_comm]
      rw [he]
      simp

/-- The sum of the products of the first row and first column lengths. -/
noncomputable def rowColumnMoment (σ : YoungDiagram) : ℕ :=
  ∑ ν ∈ subdiagramFinset σ, ν.rowLen 0 * ν.colLen 0

private theorem firstRowSum_transpose_prependRow_mixed_moment (σ : YoungDiagram) {w : ℕ}
    (hw : σ.rowLen 0 ≤ w) :
    firstRowSum (prependRow w σ hw).transpose + 1 + firstRowSum σ + rowColumnMoment σ =
      (w+1) * (subdiagramCount σ + firstRowSum σ.transpose) := by
  rw [firstRowSum_transpose_prependRow_add_one σ hw, firstRowSum, rowColumnMoment,
    firstRowSum_transpose, ← card_subdiagramFinset, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ ν ∈ subdiagramFinset σ, (w+1) * (ν.colLen 0 + 1) := by
      apply Finset.sum_congr rfl
      intro ν hν
      have hl := (rowLen_mono (mem_subdiagramFinset.mp hν) 0).trans (hw.trans (Nat.le_succ _))
      have hm : ν.rowLen 0 + ν.rowLen 0 * ν.colLen 0 = ν.rowLen 0 * (ν.colLen 0 + 1) := by ring
      rw [add_assoc, hm, ← Nat.add_mul, Nat.sub_add_cancel hl]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact congrArg ((w+1) * ·) (add_comm _ _)

/-- The residue numerator obtained by transposing a tail with one free first row. -/
noncomputable def rowColumnCovarianceNumerator (σ : YoungDiagram) : ℤ :=
  (subdiagramCount σ : ℤ) * ((rowColumnMoment σ : ℤ) + 1) -
    (firstRowSum σ : ℤ) * firstRowSum σ.transpose

/-- Transposing the new tail converts the fixed diagram's row-column covariance
into an exact residue modulo the actual count of that tail. -/
theorem tailBase_transpose_prependRow_scaled_modEq (σ : YoungDiagram) {w : ℕ} (hw : σ.rowLen 0 ≤ w) :
    let μ := (prependRow w σ hw).transpose
    (subdiagramCount σ : ℤ) * (tailBase μ : ℤ) ≡ rowColumnCovarianceNumerator σ
      [ZMOD (subdiagramCount μ : ℤ)] := by
  let μ := (prependRow w σ hw).transpose
  have hC : (subdiagramCount μ : ℤ) + (firstRowSum σ : ℤ) =
      ((w : ℤ) + 1) * (subdiagramCount σ : ℤ) := by
    dsimp only [μ]
    rw [subdiagramCount_transpose]
    exact_mod_cast subdiagramCount_prependRow_add_firstRowSum σ hw
  have hS : (firstRowSum μ : ℤ) + 1 + (firstRowSum σ : ℤ) + (rowColumnMoment σ : ℤ) =
      ((w : ℤ) + 1) * ((subdiagramCount σ : ℤ) + (firstRowSum σ.transpose : ℤ)) := by
    exact_mod_cast firstRowSum_transpose_prependRow_mixed_moment σ hw
  have hdiv : (subdiagramCount μ : ℤ) ∣
      (subdiagramCount σ : ℤ) * (firstRowSum μ : ℤ) - -rowColumnCovarianceNumerator σ := by
    refine ⟨(subdiagramCount σ : ℤ) + (firstRowSum σ.transpose : ℤ), ?_⟩
    unfold rowColumnCovarianceNumerator
    linear_combination (subdiagramCount σ : ℤ) * hS -
      ((subdiagramCount σ : ℤ) + (firstRowSum σ.transpose : ℤ)) * hC
  simpa only [neg_neg] using tailBase_scaled_modEq μ hdiv

end MixedMoment

section UnboundedVarianceAgreement

private theorem exists_prependRow_of_affine_period (σ : YoungDiagram) (m : ℕ)
    (hm : (σ.rowLen 0+1)*subdiagramCount σ ≤ m)
    (hdiv : subdiagramCount σ ∣ m+firstRowSum σ) :
    ∃ w : ℕ, ∃ hw : σ.rowLen 0 ≤ w, subdiagramCount (prependRow w σ hw)=m := by
  let L := subdiagramCount σ
  let k := (m+firstRowSum σ)/L
  have hk : k*L=m+firstRowSum σ := Nat.div_mul_cancel hdiv
  have hlarge : σ.rowLen 0+1 ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (count_pos σ)
    rw [hk]
    omega
  let w := k-1
  have hw : σ.rowLen 0 ≤ w := by dsimp only [w]; omega
  have hw' : w+1=k := Nat.sub_add_cancel (by omega)
  refine ⟨w,hw,?_⟩
  have he := subdiagramCount_prependRow_add_firstRowSum σ hw
  change subdiagramCount (prependRow w σ hw)+firstRowSum σ=(w+1)*L at he
  rw [hw',hk] at he
  omega

/-- A fixed diagram below the first row supplies complete period matches
whenever the prescribed variance and the affine count agree at unbounded
moduli. -/
theorem infinite_profile_matches_of_unbounded_variance_periods (R : ResidueProfile)
    (σ : YoungDiagram)
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime (2 * subdiagramCount σ) ∧
      subdiagramCount σ ∣ m + firstRowSum σ ∧
      2 * (subdiagramCount σ : ℤ) * (R.value m : ℤ) ≡ rowVarianceNumerator σ [ZMOD (m : ℤ)]) :
    {μ | profileMatches R μ}.Infinite := by
  intro hfin
  obtain ⟨B,hB⟩ := (hfin.image subdiagramCount).bddAbove
  let L := subdiagramCount σ
  obtain ⟨m,hm,hcop,hdiv,hmod⟩ := h (B+(σ.rowLen 0+1)*L)
  have hfit : (σ.rowLen 0+1)*subdiagramCount σ ≤ m := by
    change (σ.rowLen 0+1)*L ≤ m
    omega
  obtain ⟨w,hw,hcount⟩ := exists_prependRow_of_affine_period σ m hfit hdiv
  let μ := prependRow w σ hw
  have hmatch : profileMatches R μ :=
    (profileMatches_prependRow_iff_variance R σ hw (hcount.symm ▸ hcop)).mpr (by
      change 2*(L:ℤ)*(R.value (subdiagramCount μ):ℤ) ≡ rowVarianceNumerator σ
        [ZMOD (subdiagramCount μ:ℤ)]
      rwa [hcount])
  have hle := hB (Set.mem_image_of_mem subdiagramCount hmatch)
  change subdiagramCount μ ≤ B at hle
  change subdiagramCount μ=m at hcount
  omega

private theorem rowVarianceNumerator_nonneg (σ : YoungDiagram) :
    0 ≤ rowVarianceNumerator σ := by
  have hl : (firstRowSum σ)^2 ≤ subdiagramCount σ * firstRowSquareSum σ := by
    rw [firstRowSum,firstRowSquareSum,← card_subdiagramFinset]
    exact sq_sum_le_card_mul_sum_sq
  unfold rowVarianceNumerator
  exact sub_nonneg.mpr (by exact_mod_cast hl)

/-- If the affine period progression includes the class one, agreement with
a fixed diagram's variance at unbounded coprime moduli suffices. Agreement
can be confined to a single prime component. -/
theorem infinite_profile_matches_of_unbounded_variance_agreement (R : ResidueProfile)
    (σ : YoungDiagram) (hS : subdiagramCount σ ∣ firstRowSum σ+1)
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime (2 * subdiagramCount σ) ∧
      2 * (subdiagramCount σ : ℤ) * (R.value m : ℤ) ≡ rowVarianceNumerator σ [ZMOD (m : ℤ)]) :
    {μ | profileMatches R μ}.Infinite := by
  let L := subdiagramCount σ
  let z := (rowVarianceNumerator σ).toNat
  have hz : (z:ℤ) = rowVarianceNumerator σ :=
    Int.toNat_of_nonneg (rowVarianceNumerator_nonneg σ)
  have hn (B : ℕ) : ∃ m : ℕ, B < m ∧ m.Coprime (2*L) ∧ 2*L*R.value m ≡ z [MOD m] := by
    obtain ⟨m,hm,hcop,he⟩ := h B
    refine ⟨m,hm,hcop,Int.natCast_modEq_iff.mp ?_⟩
    push_cast
    rwa [hz]
  apply infinite_profile_matches_of_unbounded_variance_periods R σ
  intro B
  obtain ⟨m,hm,_,hmod,hr⟩ :=
    profile_unbounded_agreement_period_one R (2*L) z (2*L) B (by have := count_pos σ; dsimp [L]; omega) hn
  have hcop : m.Coprime (2*L) := Nat.coprime_of_mul_modEq_one 1
    (by simpa only [Nat.mul_one] using hmod)
  have hdiv : L ∣ m + firstRowSum σ := by
    apply Nat.modEq_zero_iff_dvd.mp
    have he := ((hmod.of_dvd (dvd_mul_left L 2)).add_right (firstRowSum σ))
    exact he.trans (Nat.modEq_zero_iff_dvd.mpr (by simpa only [add_comm] using hS))
  refine ⟨m,hm,hcop,hdiv,?_⟩
  have he := Int.natCast_modEq_iff.mpr hr
  push_cast at he
  rwa [hz] at he

private theorem infinite_power_period_tails_of_scaled_modEq (σ : YoungDiagram) (p d : ℕ)
    (z : ℤ) (transform : YoungDiagram → YoungDiagram)
    (hp : 1 < p) (hD : 0 < d) (hL : subdiagramCount σ ∣ d) (hc : p.Coprime d)
    (hS : ∃ e₀ : ℕ, subdiagramCount σ ∣ p ^ e₀ + firstRowSum σ)
    (htransform : ∀ μ, subdiagramCount (transform μ) = subdiagramCount μ)
    (hscaled : ∀ w, ∀ hw : σ.rowLen 0 ≤ w, let μ := transform (prependRow w σ hw)
      (d : ℤ) * (tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)]) :
    {μ : YoungDiagram | (∃ e : ℕ, subdiagramCount μ=p^e) ∧
      (subdiagramCount μ).Coprime d ∧
      (d : ℤ) * (tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  obtain ⟨e₀, he₀⟩ := hS
  intro hf
  obtain ⟨B,hB⟩ := (hf.image subdiagramCount).bddAbove
  let L := subdiagramCount σ
  let N := B+(σ.rowLen 0+1)*L+1
  let e := e₀ + d.totient * N
  have he : N ≤ e := by
    dsimp only [e]
    have ht : 1 ≤ d.totient := Nat.totient_pos.mpr hD
    have hmul : N ≤ d.totient * N := by
      simpa only [one_mul] using Nat.mul_le_mul_right N ht
    omega
  let m := p^e
  have hlarge : B+(σ.rowLen 0+1)*L < m := by
    have hh : e < p^e := Nat.lt_pow_self hp
    dsimp only [m]
    dsimp only [N] at he
    omega
  have hmod : m ≡ p ^ e₀ [MOD d] := by
    have hEuler : p ^ (d.totient * N) ≡ 1 [MOD d] := by
      rw [pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow N
    dsimp only [m, e]
    rw [pow_add]
    simpa only [mul_one] using hEuler.mul_left (p ^ e₀)
  have hdiv : L ∣ m+firstRowSum σ := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((hmod.of_dvd hL).add_right (firstRowSum σ)).trans
      (Nat.modEq_zero_iff_dvd.mpr he₀)
  have hfit : (σ.rowLen 0+1)*subdiagramCount σ ≤ m := by
    change (σ.rowLen 0+1)*L ≤ m
    omega
  obtain ⟨w,hw,hcount⟩ := exists_prependRow_of_affine_period σ m hfit hdiv
  let μ := transform (prependRow w σ hw)
  have hcop : (subdiagramCount μ).Coprime d := by
    change (subdiagramCount (transform (prependRow w σ hw))).Coprime _
    rw [htransform, hcount]
    exact hc.pow_left e
  have hμ : μ ∈ {μ : YoungDiagram | (∃ e : ℕ, subdiagramCount μ=p^e) ∧
      (subdiagramCount μ).Coprime d ∧
      (d : ℤ) * (tailBase μ : ℤ) ≡ z
        [ZMOD (subdiagramCount μ:ℤ)]} :=
    ⟨⟨e,(htransform _).trans hcount⟩,hcop,hscaled w hw⟩
  have hle := hB (Set.mem_image_of_mem subdiagramCount hμ)
  change subdiagramCount μ ≤ B at hle
  have hμcount : subdiagramCount μ = m := (htransform _).trans hcount
  omega

/-- Count periods that are powers of a coprime base realize the fixed
variance at arbitrarily large scales. -/
theorem infinite_power_period_variance_tails (σ : YoungDiagram) (p : ℕ) (hp : 1 < p)
    (hc : p.Coprime (2*subdiagramCount σ))
    (hS : subdiagramCount σ ∣ firstRowSum σ+1) :
    {μ : YoungDiagram | (∃ e : ℕ, subdiagramCount μ=p^e) ∧
      (subdiagramCount μ).Coprime (2*subdiagramCount σ) ∧
      2*(subdiagramCount σ:ℤ)*(tailBase μ:ℤ) ≡ rowVarianceNumerator σ
        [ZMOD (subdiagramCount μ:ℤ)]}.Infinite := by
  apply infinite_power_period_tails_of_scaled_modEq σ p (2 * subdiagramCount σ)
    (rowVarianceNumerator σ) id hp (Nat.mul_pos (by decide) (count_pos σ))
    (dvd_mul_left _ _) hc ⟨0, by simpa only [pow_zero, add_comm] using hS⟩ (fun _ => rfl)
  intro w hw
  push_cast
  exact tailBase_prependRow_scaled_modEq σ hw

/-- If the component at a single base agrees with such a variance at every
power of that base, the full profile has infinitely many matches. -/
theorem infinite_profile_matches_of_local_variance (R : ResidueProfile) (σ : YoungDiagram)
    (p : ℕ) (hp : 1 < p) (hc : p.Coprime (2*subdiagramCount σ))
    (hS : subdiagramCount σ ∣ firstRowSum σ+1)
    (h : ∀ e : ℕ, 2 * (subdiagramCount σ : ℤ) * (R.value (p^e) : ℤ) ≡
      rowVarianceNumerator σ [ZMOD ((p^e:ℕ):ℤ)]) :
    {μ | profileMatches R μ}.Infinite := by
  apply (infinite_power_period_variance_tails σ p hp hc hS).mono
  rintro μ ⟨⟨e,he⟩,hcop,hvar⟩
  apply profileMatches_of_scaled_modEq R hcop
  · push_cast; exact hvar
  · push_cast; rw [he]; exact h e

open Filter in
/-- The full fiber multiplicity diverges along any diverging sequence
approaching the fixed variance at powers of a coprime base. -/
theorem tendsto_fiber_along_local_variance {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (σ : YoungDiagram) (p : ℕ) (hp : 1 < p) (hc : p.Coprime (2*subdiagramCount σ))
    (hS : subdiagramCount σ ∣ firstRowSum σ+1) (hg : Tendsto f l atTop)
    (h : ∀ e : ℕ, ∀ᶠ i in l, 2 * (subdiagramCount σ:ℤ) * (f i:ℤ) ≡
      rowVarianceNumerator σ [ZMOD ((p^e:ℕ):ℤ)]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ=f i}) l atTop := by
  apply tendsto_fiber_of_eventual_tail_matches (infinite_power_period_variance_tails σ p hp hc hS) hg
  rintro μ ⟨⟨e,he⟩,hcop,hvar⟩
  filter_upwards [h e] with i hi
  apply tailMatches_of_scaled_modEq hcop
  · push_cast; exact hvar
  · push_cast; rw [he]; exact hi

end UnboundedVarianceAgreement

section LocalCovarianceAgreement

/-- If one power of the coprime base lies in the affine period class of the
fixed diagram, transposed one-row extensions realize its covariance residue
at arbitrarily large powers of that base. -/
theorem infinite_power_period_covariance_tails (σ : YoungDiagram) (p : ℕ)
    (hp : 1 < p) (hc : p.Coprime (subdiagramCount σ))
    (hS : ∃ e₀ : ℕ, subdiagramCount σ ∣ p ^ e₀ + firstRowSum σ) :
    {μ : YoungDiagram | (∃ e : ℕ, subdiagramCount μ = p ^ e) ∧
      (subdiagramCount μ).Coprime (subdiagramCount σ) ∧
      (subdiagramCount σ : ℤ) * (tailBase μ : ℤ) ≡ rowColumnCovarianceNumerator σ
        [ZMOD (subdiagramCount μ : ℤ)]}.Infinite := by
  apply infinite_power_period_tails_of_scaled_modEq σ p (subdiagramCount σ)
    (rowColumnCovarianceNumerator σ) YoungDiagram.transpose hp (count_pos σ)
    (dvd_refl _) hc hS subdiagramCount_transpose
  exact fun _ hw => tailBase_transpose_prependRow_scaled_modEq σ hw

/-- Agreement in the powers of one coprime base with the covariance residue is
sufficient for infinitely many full-period matches. -/
theorem infinite_profile_matches_of_local_covariance (R : ResidueProfile) (σ : YoungDiagram)
    (p : ℕ) (hp : 1 < p) (hc : p.Coprime (subdiagramCount σ))
    (hS : ∃ e₀ : ℕ, subdiagramCount σ ∣ p ^ e₀ + firstRowSum σ)
    (h : ∀ e : ℕ, (subdiagramCount σ : ℤ) * (R.value (p ^ e) : ℤ) ≡
      rowColumnCovarianceNumerator σ [ZMOD ((p ^ e : ℕ) : ℤ)]) :
    {μ | profileMatches R μ}.Infinite := by
  apply (infinite_power_period_covariance_tails σ p hp hc hS).mono
  rintro μ ⟨⟨e, he⟩, hcop, hcov⟩
  apply profileMatches_of_scaled_modEq R hcop hcov
  rw [he]
  exact h e

open Filter in
/-- Full fiber sizes grow along any diverging sequence with eventual agreement
in each power of a coprime base with the covariance residue. -/
theorem tendsto_fiber_along_local_covariance {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (σ : YoungDiagram) (p : ℕ) (hp : 1 < p) (hc : p.Coprime (subdiagramCount σ))
    (hS : ∃ e₀ : ℕ, subdiagramCount σ ∣ p ^ e₀ + firstRowSum σ) (hg : Tendsto f l atTop)
    (h : ∀ e : ℕ, ∀ᶠ i in l, (subdiagramCount σ : ℤ) * (f i : ℤ) ≡
      rowColumnCovarianceNumerator σ [ZMOD ((p ^ e : ℕ) : ℤ)]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  apply tendsto_fiber_of_eventual_tail_matches (infinite_power_period_covariance_tails σ p hp hc hS) hg
  rintro μ ⟨⟨e, he⟩, hcop, hcov⟩
  filter_upwards [h e] with i hi
  apply tailMatches_of_scaled_modEq hcop hcov
  rw [he]
  exact hi

end LocalCovarianceAgreement


section PrimaryPowerPeriods

private theorem firstRowSum_prependRow_normalized_variance (σ : YoungDiagram) {w g d s : ℕ}
    (hw : σ.rowLen 0 ≤ w) (hg : 0 < g)
    (hL : subdiagramCount σ = g*d) (hS : firstRowSum σ = g*s) :
    let μ := prependRow w σ hw
    2*(d:ℤ)*firstRowSum μ + ((d:ℤ)*firstRowSquareSum σ-(g:ℤ)*(s:ℤ)^2) =
      (subdiagramCount μ:ℤ)*((w:ℤ)*d+s) := by
  dsimp only
  have he := firstRowSum_variance_factorization σ hw
  dsimp only [rowVarianceNumerator] at he
  rw [hL,hS] at he
  push_cast at he
  have hh : (g:ℤ) * (2*(d:ℤ)*firstRowSum (prependRow w σ hw) +
        ((d:ℤ)*firstRowSquareSum σ-(g:ℤ)*(s:ℤ)^2) -
      (subdiagramCount (prependRow w σ hw):ℤ)*((w:ℤ)*d+s)) = 0 := by
    linear_combination he
  have hg' : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hg')

private theorem firstRowSum_transpose_prependRow_normalized_covariance
    (σ : YoungDiagram) {w g d s m : ℕ} (hw : σ.rowLen 0 ≤ w)
    (hL : subdiagramCount σ = g*d) (hS : firstRowSum σ = g*s)
    (hm : subdiagramCount (prependRow w σ hw) = g*m) :
    (d:ℤ)*firstRowSum (prependRow w σ hw).transpose +
        ((d:ℤ)*((rowColumnMoment σ:ℤ)+1)-(s:ℤ)*firstRowSum σ.transpose) =
      (m:ℤ)*(subdiagramCount σ+firstRowSum σ.transpose) := by
  have he := subdiagramCount_prependRow_add_firstRowSum σ hw
  rw [hL,hS,hm] at he
  have hg : 0 < g := Nat.pos_of_mul_pos_right (hL ▸ count_pos σ)
  have hz : m+s = (w+1)*d := by
    apply Nat.eq_of_mul_eq_mul_left hg
    simpa only [Nat.mul_add, mul_left_comm (w+1), mul_assoc] using he
  have hz' : (m:ℤ)+(s:ℤ) = ((w:ℤ)+1)*(d:ℤ) := by exact_mod_cast hz
  have hmix : (firstRowSum (prependRow w σ hw).transpose:ℤ) + 1 +
      (firstRowSum σ:ℤ) + (rowColumnMoment σ:ℤ) =
        ((w:ℤ)+1)*((subdiagramCount σ:ℤ)+(firstRowSum σ.transpose:ℤ)) := by
    exact_mod_cast firstRowSum_transpose_prependRow_mixed_moment σ hw
  have hS' : (firstRowSum σ:ℤ) = (g:ℤ)*(s:ℤ) := by exact_mod_cast hS
  have hL' : (subdiagramCount σ:ℤ) = (g:ℤ)*(d:ℤ) := by exact_mod_cast hL
  rw [hS',hL'] at hmix
  rw [hL']
  linear_combination (d:ℤ)*hmix - ((g:ℤ)*d+firstRowSum σ.transpose)*hz'

private theorem tailBase_prependRow_normalized_variance_modEq (σ : YoungDiagram) {w g d s : ℕ}
    (hw : σ.rowLen 0 ≤ w) (hg : 0 < g) (hL : subdiagramCount σ = g*d)
    (hS : firstRowSum σ = g*s) :
    let μ := prependRow w σ hw
    let q := subdiagramCount μ
    2*(d:ℤ)*tailBase μ ≡ (d:ℤ)*firstRowSquareSum σ-(g:ℤ)*(s:ℤ)^2 -
      (q:ℤ)*((w:ℤ)*d+s) [ZMOD 2*(q:ℤ)] := by
  dsimp only
  let μ := prependRow w σ hw
  let q := subdiagramCount μ
  have hsum : (q:ℤ) ∣ (tailBase μ:ℤ)+firstRowSum μ := by
    rw [← Int.natCast_add, Int.natCast_dvd_natCast]
    change q ∣ subdiagramCount (prependRow (tailWidth μ) μ (tailWidth_le μ)) + firstRowSum μ
    rw [subdiagramCount_prependRow_add_firstRowSum]
    exact dvd_mul_left _ _
  obtain ⟨b,hb⟩ := hsum
  have he := firstRowSum_prependRow_normalized_variance σ hw hg hL hS
  dsimp only at he
  change 2*(d:ℤ)*tailBase μ ≡ _ [ZMOD 2*(q:ℤ)]
  refine Int.modEq_iff_dvd.mpr ⟨-(d:ℤ)*b,?_⟩
  change (d:ℤ)*firstRowSquareSum σ-(g:ℤ)*(s:ℤ)^2 -
    (q:ℤ)*((w:ℤ)*d+s)-2*(d:ℤ)*tailBase μ = _
  change 2*(d:ℤ)*firstRowSum μ + ((d:ℤ)*firstRowSquareSum σ-(g:ℤ)*(s:ℤ)^2) =
    (q:ℤ)*((w:ℤ)*d+s) at he
  linear_combination he - 2*(d:ℤ)*hb

private theorem tailBase_transpose_prependRow_normalized_covariance_modEq (σ : YoungDiagram)
    {w g d s m : ℕ} (hw : σ.rowLen 0 ≤ w) (hL : subdiagramCount σ = g*d)
    (hS : firstRowSum σ = g*s) (hm : subdiagramCount (prependRow w σ hw) = g*m) :
    let μ := (prependRow w σ hw).transpose
    (d:ℤ)*tailBase μ ≡ (d:ℤ)*((rowColumnMoment σ:ℤ)+1) -
      (s:ℤ)*firstRowSum σ.transpose - (m:ℤ)*firstRowSum σ.transpose
      [ZMOD (subdiagramCount μ:ℤ)] := by
  intro μ
  have hq : subdiagramCount μ = g*m := (subdiagramCount_transpose _).trans hm
  let z : ℤ := (d:ℤ)*((rowColumnMoment σ:ℤ)+1) -
    (s:ℤ)*firstRowSum σ.transpose - (m:ℤ)*firstRowSum σ.transpose
  have he := firstRowSum_transpose_prependRow_normalized_covariance σ hw hL hS hm
  have hg' : (subdiagramCount σ:ℤ) = (g:ℤ)*(d:ℤ) := by exact_mod_cast hL
  have hq' : (subdiagramCount μ:ℤ) = (g:ℤ)*(m:ℤ) := by exact_mod_cast hq
  rw [hg'] at he
  have hdiv : (subdiagramCount μ:ℤ) ∣ (d:ℤ)*firstRowSum μ - -z := by
    refine ⟨d,?_⟩
    rw [hq']
    dsimp only [z,μ]
    linear_combination he
  simpa only [neg_neg] using tailBase_scaled_modEq μ hdiv

private theorem exists_large_prependRow_primary_power (σ : YoungDiagram)
    {p g d s : ℕ} (hp : 1 < p) (hL : subdiagramCount σ = g*d)
    (hS : firstRowSum σ = g*s) (hcop : p.Coprime d) {e₀ : ℕ} (hseed : d ∣ p^e₀+s)
    (B : ℕ) :
    ∃ e > B, ∃ w : ℕ, ∃ hw : σ.rowLen 0 ≤ w, subdiagramCount (prependRow w σ hw) = g*p^e := by
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hL ▸ count_pos σ)
  let N := B+(σ.rowLen 0+1)*d+1
  let e := e₀+d.totient*N
  have hN : N ≤ e := (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hd)).trans (Nat.le_add_left _ _)
  have hmod : p^e ≡ p^e₀ [MOD d] := by
    dsimp only [e]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using ((Nat.ModEq.pow_totient hcop).pow N).mul_left (p^e₀)
  have hdiv : d ∣ p^e+s := Nat.modEq_zero_iff_dvd.mp
    ((hmod.add_right s).trans (Nat.modEq_zero_iff_dvd.mpr hseed))
  have hlarge : (σ.rowLen 0+1)*d ≤ p^e := by
    have hh := Nat.lt_pow_self hp (n := e)
    dsimp only [N] at hN
    omega
  have hfit : (σ.rowLen 0+1)*subdiagramCount σ ≤ g*p^e := by
    rw [hL, mul_left_comm]
    exact Nat.mul_le_mul_left _ hlarge
  have hperiod : subdiagramCount σ ∣ g*p^e+firstRowSum σ := by
    rw [hL,hS,← mul_add]
    exact mul_dvd_mul_left g hdiv
  obtain ⟨w,hw,he⟩ := exists_prependRow_of_affine_period σ (g*p^e) hfit hperiod
  exact ⟨e,by dsimp only [N] at hN; omega,w,hw,he⟩

/-- Tails constructed from a fixed lower diagram by adding one row and
optionally transposing, with full periods among powers of a fixed base. -/
def powerPeriodFirstRowTails (σ : YoungDiagram) (transform : YoungDiagram → YoungDiagram)
    (p k : ℕ) : Set YoungDiagram :=
  {μ | ∃ w, ∃ hw : σ.rowLen 0 ≤ w, μ = transform (prependRow w σ hw) ∧
    ∃ e, subdiagramCount μ = p^k*p^e}

private theorem exists_large_count_of_infinite_tails {T : Set YoungDiagram} (h : T.Infinite)
    (B : ℕ) : ∃ μ ∈ T, B < subdiagramCount μ := by
  by_contra! hn
  apply h
  refine ((Set.finite_lt_nat (B+1)).biUnion (fun q _ => subdiagramCount_fiber_finite q)).subset ?_
  intro μ hμ
  exact Set.mem_iUnion₂.mpr ⟨subdiagramCount μ,Nat.lt_succ_of_le (hn μ hμ),rfl⟩

private theorem powerPeriodFirstRowTails_infinite_of_phase
    (σ : YoungDiagram) (transform : YoungDiagram → YoungDiagram)
    {p k d s : ℕ} (hp : 1 < p) (hcop : p.Coprime d)
    (hL : subdiagramCount σ = p^k*d) (hS : firstRowSum σ = p^k*s)
    (hcount : ∀ μ, subdiagramCount (transform μ) = subdiagramCount μ)
    {e₀ : ℕ} (hphase : d ∣ p^e₀+s) :
    (powerPeriodFirstRowTails σ transform p k).Infinite := by
  intro hfin
  obtain ⟨B,hB⟩ := (hfin.image subdiagramCount).bddAbove
  obtain ⟨e,he,w,hw,hq⟩ :=
    exists_large_prependRow_primary_power σ hp hL hS hcop hphase B
  let μ := transform (prependRow w σ hw)
  have hm : subdiagramCount μ = p^k*p^e := (hcount _).trans hq
  have hmem : μ ∈ powerPeriodFirstRowTails σ transform p k :=
    ⟨w,hw,rfl,e,hm⟩
  have hgt : B < subdiagramCount μ := by
    rw [hm]
    exact (he.trans (Nat.lt_pow_self hp)).trans_le
      (Nat.le_mul_of_pos_left _ (pow_pos (Nat.zero_lt_of_lt hp) _))
  exact hgt.not_ge (hB (Set.mem_image_of_mem subdiagramCount hmem))

private theorem infinite_powerPeriodFirstRowTails_matches_iff
    (R : ResidueProfile) (σ : YoungDiagram) (transform : YoungDiagram → YoungDiagram)
    {p k d s a : ℕ} {z : ℤ} (hp : 1 < p) (hpd : p.Coprime d) (hpa : p.Coprime a)
    (hL : subdiagramCount σ = p^k*d) (hS : firstRowSum σ = p^k*s)
    (hcount : ∀ μ, subdiagramCount (transform μ) = subdiagramCount μ)
    (hres : ∀ μ ∈ powerPeriodFirstRowTails σ transform p k,
      (a:ℤ)*tailBase μ ≡ z [ZMOD (subdiagramCount μ:ℤ)]) :
    {μ | μ ∈ powerPeriodFirstRowTails σ transform p k ∧ profileMatches R μ}.Infinite ↔
      (∃ e, d ∣ p^e+s) ∧ ∀ e, R.agreesAt a z (p^e) := by
  let T : Set YoungDiagram := {μ | μ ∈ powerPeriodFirstRowTails σ transform p k ∧ profileMatches R μ}
  change T.Infinite ↔ _
  constructor
  · intro hinf
    constructor
    · obtain ⟨μ,hwitness,_⟩ := hinf.nonempty
      obtain ⟨w,hw,rfl,e,he⟩ := hwitness
      have hh := subdiagramCount_prependRow_add_firstRowSum σ hw
      rw [hcount] at he
      rw [he,hS,hL,← mul_add] at hh
      have h := Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.zero_lt_of_lt hp) k)
        (hh.trans (mul_left_comm (w+1) _ _))
      exact ⟨e,w+1,h.trans (mul_comm _ _)⟩
    · intro j
      obtain ⟨μ,hμ,hlarge⟩ := exists_large_count_of_infinite_tails hinf (p^j)
      have hq : 0 < subdiagramCount μ := count_pos _
      obtain ⟨_,_,_,e,he⟩ := hμ.1
      have hj : p^j ∣ subdiagramCount μ := by
        rw [he,← pow_add]
        rw [he,← pow_add] at hlarge
        exact Nat.pow_dvd_pow p ((Nat.pow_lt_pow_iff_right hp).mp hlarge).le
      have ht : tailBase μ ≡ R.value (subdiagramCount μ) [MOD subdiagramCount μ] := by
        change tailBase μ % subdiagramCount μ = R.value (subdiagramCount μ) % subdiagramCount μ
        rw [Nat.mod_eq_of_lt (R.value_lt _ hq)]
        exact hμ.2
      have hagr : R.agreesAt a z (subdiagramCount μ) :=
        ((Int.natCast_modEq_iff.mpr ht).symm.mul_left (a:ℤ)).trans (hres μ hμ.1)
      exact profile_agreesAt_of_dvd R hq (pow_pos (Nat.zero_lt_of_lt hp) _) hj hagr
  · rintro ⟨⟨e₀,he₀⟩,hR⟩
    apply (powerPeriodFirstRowTails_infinite_of_phase σ transform hp hpd hL hS hcount he₀).mono
    intro μ hμ
    have hmem := hμ
    obtain ⟨_,_,_,e,hm⟩ := hμ
    refine ⟨hmem,?_⟩
    apply profileMatches_of_scaled_modEq R
      (hm.symm ▸ (by rw [← pow_add]; exact hpa.pow_left (k+e))) (hres μ hmem)
    rw [hm,← pow_add]
    exact hR (k+e)

/-- At odd bases, exact prime-power periods of row extensions are governed
by the variance after removing the primary part of the lower count. The
denominator of this reduced variance is coprime to the base. -/
theorem infinite_primary_power_variance_matches_iff (R : ResidueProfile) (σ : YoungDiagram)
    {p k d s : ℕ} (hp : 1 < p) (hcop : p.Coprime (2*d))
    (hL : subdiagramCount σ = p^k*d) (hS : firstRowSum σ = p^k*s) :
    {μ | μ ∈ powerPeriodFirstRowTails σ id p k ∧ profileMatches R μ}.Infinite ↔
      (∃ e, d ∣ p^e+s) ∧
        ∀ e, R.agreesAt (2*d) ((d:ℤ)*firstRowSquareSum σ-(p^k:ℕ)*((s:ℤ)^2)) (p^e) := by
  apply infinite_powerPeriodFirstRowTails_matches_iff R σ id hp
    (hcop.coprime_dvd_right (dvd_mul_left d 2)) hcop hL hS (fun _ => rfl)
  rintro μ ⟨w,hw,rfl,e,he⟩
  have heq := (tailBase_prependRow_normalized_variance_modEq σ hw
    (pow_pos (Nat.zero_lt_of_lt hp) k) hL hS).of_dvd (dvd_mul_left _ (2:ℤ))
  apply heq.trans
  let q := subdiagramCount (prependRow w σ hw)
  have ht : (q:ℤ)*((w:ℤ)*d+s) ≡ 0 [ZMOD (q:ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-((w:ℤ)*d+s),by ring⟩
  simpa only [sub_zero] using (Int.ModEq.refl _).sub ht

private theorem tailBase_primary_power_covariance_modEq (σ : YoungDiagram) {p k d s : ℕ}
    (hL : subdiagramCount σ = p^k*d) (hS : firstRowSum σ = p^k*s)
    (hA : p^k ∣ firstRowSum σ.transpose) {μ : YoungDiagram}
    (hmem : μ ∈ powerPeriodFirstRowTails σ YoungDiagram.transpose p k) :
    (d:ℤ)*tailBase μ ≡ (d:ℤ)*((rowColumnMoment σ:ℤ)+1) -
      (s:ℤ)*firstRowSum σ.transpose [ZMOD (subdiagramCount μ:ℤ)] := by
  obtain ⟨w,hw,rfl,e,he⟩ := hmem
  rw [subdiagramCount_transpose] at he
  have heq := tailBase_transpose_prependRow_normalized_covariance_modEq σ hw hL hS he
  apply heq.trans
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨u,hu⟩ := hA
  rw [subdiagramCount_transpose,he,hu]
  refine ⟨u,?_⟩
  push_cast
  ring

/-- Transposed first-row extensions give infinitely many matches at powers
of the chosen base when its primary factor divides both width and height sums.
The exact criterion is the reduced covariance and an attainable period phase. -/
theorem infinite_primary_power_covariance_matches_iff (R : ResidueProfile) (σ : YoungDiagram)
    {p k d s : ℕ} (hp : 1 < p) (hcop : p.Coprime d)
    (hL : subdiagramCount σ = p^k*d) (hS : firstRowSum σ = p^k*s)
    (hA : p^k ∣ firstRowSum σ.transpose) :
    {μ | μ ∈ powerPeriodFirstRowTails σ YoungDiagram.transpose p k ∧ profileMatches R μ}.Infinite ↔
      (∃ e, d ∣ p^e+s) ∧
        ∀ e, R.agreesAt d ((d:ℤ)*((rowColumnMoment σ:ℤ)+1)-
          (s:ℤ)*firstRowSum σ.transpose) (p^e) := by
  apply infinite_powerPeriodFirstRowTails_matches_iff R σ YoungDiagram.transpose hp hcop hcop
    hL hS subdiagramCount_transpose
  exact fun _ hμ => tailBase_primary_power_covariance_modEq σ hL hS hA hμ


open Filter in
/-- Fiber counts tend to infinity along any diverging inputs that approach
the reduced covariance in the powers of the chosen base. -/
theorem tendsto_fiber_along_primary_power_covariance {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    (σ : YoungDiagram) {p k d s : ℕ} (hp : 1 < p) (hcop : p.Coprime d)
    (hL : subdiagramCount σ = p^k*d) (hS : firstRowSum σ = p^k*s)
    (hA : p^k ∣ firstRowSum σ.transpose) {e₀ : ℕ} (hphase : d ∣ p^e₀+s)
    (hg : Tendsto f l atTop)
    (h : ∀ e, ∀ᶠ i in l, (d:ℤ)*(f i:ℤ) ≡ (d:ℤ)*((rowColumnMoment σ:ℤ)+1) -
      (s:ℤ)*firstRowSum σ.transpose [ZMOD ((p^e:ℕ):ℤ)]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  apply tendsto_fiber_of_eventual_tail_matches
    (powerPeriodFirstRowTails_infinite_of_phase σ YoungDiagram.transpose hp hcop hL hS
      subdiagramCount_transpose hphase) hg
  intro μ hμ
  have hmem := hμ
  obtain ⟨_,_,_,e,hm⟩ := hμ
  filter_upwards [h (k+e)] with i hi
  apply tailMatches_of_scaled_modEq
    (hm.symm ▸ (by rw [← pow_add]; exact hcop.pow_left (k+e)))
    (tailBase_primary_power_covariance_modEq σ hL hS hA hmem)
  rw [hm,← pow_add]
  exact hi


private theorem finite_of_primary_power_discrepancy (R : ResidueProfile) (T : Set YoungDiagram)
    {p k d : ℕ} (hp : 1 < p) (z : ℤ)
    (hT : ∀ μ ∈ T, ∃ e : ℕ, subdiagramCount μ ≤ p^(k+e) ∧
      ∃ c : ℤ, ¬ ((p^k:ℕ):ℤ) ∣ c ∧
        (d:ℤ)*R.value (p^(k+e)) ≡ z-((p^e:ℕ):ℤ)*c [ZMOD ((p^(k+e):ℕ):ℤ)]) :
    T.Finite := by
  by_contra! h
  obtain ⟨μ,hμ⟩ := h.nonempty
  obtain ⟨e,_,c,hc,hr⟩ := hT μ hμ
  obtain ⟨ν,hν,hbig⟩ := exists_large_count_of_infinite_tails h (p^(k+(k+e)))
  obtain ⟨e',he',c',_,hr'⟩ := hT ν hν
  have he : k+e ≤ e' := by
    have hlt := (Nat.pow_lt_pow_iff_right hp).mp (hbig.trans_le he')
    omega
  have hpos : 0 < p := Nat.zero_lt_of_lt hp
  have hd : p^(k+e) ∣ p^e' := Nat.pow_dvd_pow p he
  have hd' : p^(k+e) ∣ p^(k+e') := Nat.pow_dvd_pow p (by omega)
  have hsmall := profile_value_modEq_of_dvd R (pow_pos hpos _) (pow_pos hpos _) hd'
  have hsmall' := (Int.natCast_modEq_iff.mpr hsmall).mul_left (d:ℤ)
  have hr'' := (hr'.of_dvd (Int.natCast_dvd_natCast.mpr hd'))
  have hm : ((p^e':ℕ):ℤ)*c' ≡ 0 [ZMOD ((p^(k+e):ℕ):ℤ)] :=
    Int.modEq_iff_dvd.mpr (by
      rw [zero_sub,Int.dvd_neg]
      exact (Int.natCast_dvd_natCast.mpr hd).trans (dvd_mul_right _ _))
  have hzero : (d:ℤ)*R.value (p^(k+e)) ≡ z [ZMOD ((p^(k+e):ℕ):ℤ)] := by
    exact hsmall'.symm.trans (hr''.trans (by simpa only [sub_zero] using (Int.ModEq.refl z).sub hm))
  have hh := (hzero.symm.trans hr).dvd
  have hh' : ((p^(k+e):ℕ):ℤ) ∣ ((p^e:ℕ):ℤ)*c := by
    apply Int.dvd_neg.mp
    convert hh using 1; ring
  rw [pow_add, Nat.cast_mul, mul_comm ((p^k:ℕ):ℤ)] at hh'
  exact hc (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast (pow_pos hpos e).ne') hh')

/-- A transposed first-row family with exact prime-power periods cannot
match one profile infinitely often if the primary part fails to divide the
height sum. -/
theorem finite_primary_power_covariance_matches_of_not_dvd (R : ResidueProfile) (σ : YoungDiagram)
    {p k d s : ℕ} (hp : 1 < p)
    (hL : subdiagramCount σ = p^k*d) (hS : firstRowSum σ = p^k*s)
    (hA : ¬ p^k ∣ firstRowSum σ.transpose) :
    {μ | μ ∈ powerPeriodFirstRowTails σ YoungDiagram.transpose p k ∧ profileMatches R μ}.Finite := by
  apply finite_of_primary_power_discrepancy R _ hp
    ((d:ℤ)*((rowColumnMoment σ:ℤ)+1)-(s:ℤ)*firstRowSum σ.transpose)
    (k := k) (d := d)
  intro μ hμ
  obtain ⟨⟨w,hw,rfl,e,he⟩,hm⟩ := hμ
  have hv : subdiagramCount (prependRow w σ hw) = p^k*p^e :=
    (subdiagramCount_transpose _).symm.trans he
  have hr := tailBase_transpose_prependRow_normalized_covariance_modEq σ hw hL hS hv
  have ht : tailBase (prependRow w σ hw).transpose ≡
      R.value (subdiagramCount (prependRow w σ hw).transpose)
        [MOD subdiagramCount (prependRow w σ hw).transpose] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (R.value_lt _ (count_pos _))]
    exact hm
  have h := ((Int.natCast_modEq_iff.mpr ht).symm.mul_left (d:ℤ)).trans hr
  rw [he,← pow_add] at h ⊢
  exact ⟨e,le_rfl,_,fun hd => hA (Int.natCast_dvd_natCast.mp hd),h⟩

/-- For a fixed lower diagram, only finitely many untransposed row extensions
of dyadic period can match a compatible profile. The variance formula has a
half-period term at every sufficiently large dyadic period. -/
theorem finite_dyadic_power_variance_matches (R : ResidueProfile) (σ : YoungDiagram)
    {k d s : ℕ} (hodd : (2:ℕ).Coprime d)
    (hL : subdiagramCount σ = 2^k*d) (hS : firstRowSum σ = 2^k*s) :
    {μ | μ ∈ powerPeriodFirstRowTails σ id 2 k ∧ profileMatches R μ}.Finite := by
  let T := {μ : YoungDiagram | μ ∈ powerPeriodFirstRowTails σ id 2 k ∧
    profileMatches R μ ∧ 2^k < subdiagramCount μ}
  have hT : T.Finite := by
    apply finite_of_primary_power_discrepancy R T (by decide : 1 < 2)
      ((d:ℤ)*firstRowSquareSum σ-(2^k:ℕ)*((s:ℤ)^2))
      (k := k+1) (d := 2*d)
    intro μ hμ
    obtain ⟨⟨w,hw,rfl,e,he⟩,hmatch,hgt⟩ := hμ
    change subdiagramCount (prependRow w σ hw) = 2^k*2^e at he
    let ν := prependRow w σ hw
    let q := subdiagramCount ν
    have hq : q = 2^k*2^e := he
    have he₀ : e ≠ 0 := by
      rintro rfl
      rw [pow_zero,mul_one] at hq
      exact (lt_irrefl _) (hq ▸ hgt)
    have hwid := subdiagramCount_prependRow_add_firstRowSum σ hw
    rw [he,hS,hL,← mul_add,mul_left_comm (w+1)] at hwid
    have hwid' := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (2:ℕ)) k) hwid
    have hsum : 2^e+(w*d+s) = 2*(w*d)+d := by
      rw [Nat.add_mul,one_mul] at hwid'
      omega
    have hwodd : ¬(2:ℕ) ∣ w*d+s := by
      intro h
      have hD : 2 ∣ 2^e+(w*d+s) := Nat.dvd_add (dvd_pow_self _ he₀) h
      rw [hsum] at hD
      have hD' := Nat.dvd_sub hD (dvd_mul_right 2 (w*d))
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hodd) (by simpa only [Nat.add_sub_cancel_left] using hD')
    have h2q : (2:ℕ)^(k+1+e) = 2*q := by rw [hq,show k+1+e=k+e+1 by omega,pow_succ',pow_add]
    have ht : tailBase ν ≡ R.value q [MOD q] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (R.value_lt _ (count_pos _))]
      exact hmatch
    have hR := profile_value_modEq_of_dvd R (Nat.mul_pos (by decide) (count_pos ν)) (count_pos ν)
      (dvd_mul_left q 2)
    have hR' := ((Int.natCast_modEq_iff.mpr (hR.trans ht.symm)).mul_left' (c := (2:ℤ))).mul_left (d:ℤ)
    have heq := tailBase_prependRow_normalized_variance_modEq σ hw
      (pow_pos (by decide : 0 < (2:ℕ)) k) hL hS
    have hR'' : (2*(d:ℤ))*(R.value (2*q):ℤ) ≡ (2*(d:ℤ))*(tailBase ν:ℤ) [ZMOD ((2*q:ℕ):ℤ)] := by
      push_cast
      simpa only [← mul_assoc,mul_comm (d:ℤ) 2] using hR'
    have hbig : (2*(d:ℤ))*(R.value (2*q):ℤ) ≡
        (d:ℤ)*firstRowSquareSum σ-(2^k:ℕ)*((s:ℤ)^2) -
          (2^e:ℕ)*((2^k:ℕ)*((w:ℤ)*d+s)) [ZMOD ((2*q:ℕ):ℤ)] := by
      have h := hR''.trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using heq)
      rw [hq] at h ⊢
      rw [he] at h
      push_cast at h ⊢
      convert h using 1; ring
    refine ⟨e,by rw [h2q]; exact Nat.le_mul_of_pos_left _ (by decide),
      ((2^k:ℕ):ℤ)*((w:ℤ)*d+s),?_,?_⟩
    · intro h
      have hn : (2:ℕ)^(k+1) ∣ (2:ℕ)^k*(w*d+s) := Int.natCast_dvd_natCast.mp (by
        simpa only [Nat.cast_mul, Nat.cast_add] using h)
      rw [pow_succ] at hn
      obtain ⟨t,ht'⟩ := hn
      have hh : (2:ℕ)^k*(w*d+s) = 2^k*(2*t) := by rw [ht']; ring
      exact hwodd ⟨t,Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hh⟩
    · rw [h2q]
      push_cast
      exact hbig
  refine (hT.union (subdiagramCount_fiber_finite (2^k))).subset ?_
  rintro μ ⟨hμ,hm⟩
  by_cases hgt : 2^k < subdiagramCount μ
  · exact .inl ⟨hμ,hm,hgt⟩
  · obtain ⟨_,_,_,e,he⟩ := hμ
    have hge : 2^k ≤ subdiagramCount μ := he ▸
      Nat.le_mul_of_pos_right _ (pow_pos (by decide) e)
    exact .inr (le_antisymm (Nat.le_of_not_gt hgt) hge)



private theorem squareTwo_rowColumnMoment : rowColumnMoment (fromRows [2,2]) = 13 := by
  classical
  let f (i : Fin 6) := fromRows (![[],[1],[2],[1,1],[2,1],[2,2]] i)
  have hinj : Function.Injective f := by
    have hc : Function.Injective (fun i => (f i).cells) := by decide +kernel
    exact fun _ _ h => hc (congrArg YoungDiagram.cells h)
  let F := Finset.univ.map ⟨f,hinj⟩
  have hs : F ⊆ subdiagramFinset (fromRows [2,2]) := by
    intro μ hμ
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hμ
    apply mem_subdiagramFinset.mpr
    change (f i).cells ⊆ (fromRows [2,2]).cells
    have hall : ∀ i : Fin 6, (f i).cells ⊆ (fromRows [2,2]).cells := by decide +kernel
    exact hall i
  have hcount : subdiagramCount (fromRows [2,2]) = 6 := by
    rw [subdiagramCount_fromRows]
    decide +kernel
  have he : F = subdiagramFinset (fromRows [2,2]) := by
    refine Finset.eq_of_subset_of_card_le hs ?_
    rw [card_subdiagramFinset,hcount]
    simp [F]
  rw [rowColumnMoment,← he]
  change (∑ ν ∈ F, ν.rowLen 0 * ν.colLen 0) = 13
  dsimp only [F]
  rw [Finset.sum_map]
  let h (i : Fin 6) : ℕ := ![0,1,1,2,2,2] i
  have hnone : ∀ i : Fin 6, (h i,0) ∉ f i := by decide +kernel
  have hlast : ∀ i : Fin 6, 0 < h i → (h i-1,0) ∈ f i := by decide +kernel
  have hlen (i : Fin 6) : (f i).colLen 0 = h i := by
    apply le_antisymm
    · exact Nat.le_of_not_gt fun hl => hnone i (YoungDiagram.mem_iff_lt_colLen.mpr hl)
    · by_cases hi : h i = 0
      · simp [hi]
      · have hh := YoungDiagram.mem_iff_lt_colLen.mp (hlast i (Nat.pos_of_ne_zero hi))
        omega
  change (∑ i : Fin 6, (f i).rowLen 0 * (f i).colLen 0) = 13
  calc
    _ = ∑ i : Fin 6, (f i).rowLen 0 * h i := Finset.sum_congr rfl fun i _ => by rw [hlen i]
    _ = 13 := by
      simp only [f,h,rowLen_fromRows,Fin.sum_univ_succ,Fin.sum_univ_zero]
      decide +kernel

open Filter in
/-- The square of side two, despite its even subdiagram count, gives exact
dyadic periods and fiber growth towards the dyadic value `10/3`. -/
theorem tendsto_fiber_along_dyadic_ten_thirds :
    Tendsto (fun j : ℕ =>
      Set.ncard {μ : YoungDiagram |
        subdiagramCount μ = (10+2^(2*j+1))/3}) atTop atTop := by
  let σ := fromRows [2,2]
  have hcount : subdiagramCount σ = 6 :=
    (rectangle_row_moments 2 2).1.trans (by decide)
  have hS : firstRowSum σ = 8 := (rectangle_row_moments 2 2).2.trans (by decide)
  have htr : σ.transpose = σ := by
    apply YoungDiagram.ext
    decide +kernel
  have hA : firstRowSum σ.transpose = 8 := by rw [htr,hS]
  have hm : rowColumnMoment σ = 13 := squareTwo_rowColumnMoment
  have hdiv (j : ℕ) : 3 ∣ 10+2^(2*j+1) := by
    have he : (2:ℕ)^(2*j+1) ≡ 2 [MOD 3] := by
      rw [pow_succ,pow_mul]
      simpa only [one_pow,one_mul] using (((by decide : (2:ℕ)^2 ≡ 1 [MOD 3]).pow j).mul_right 2)
    exact Nat.modEq_zero_iff_dvd.mp ((he.add_left 10).trans (by decide))
  have hval (j : ℕ) : 3*((10+2^(2*j+1))/3) = 10+2^(2*j+1) :=
    Nat.mul_div_cancel' (hdiv j)
  apply tendsto_fiber_along_primary_power_covariance σ
    (p := 2) (k := 1) (d := 3) (s := 4) (e₀ := 1) (by decide) (by decide)
    hcount hS (hA.symm ▸ (by decide)) (by decide)
  · apply tendsto_atTop_atTop.mpr
    intro B
    refine ⟨3*B,fun j hj => ?_⟩
    have hpow := Nat.lt_pow_self (by decide : 1 < 2) (n := 2*j+1)
    have he := hval j
    omega
  · intro e
    filter_upwards [eventually_ge_atTop e] with j hj
    have hz : (3:ℤ) * (((10+2^(2*j+1))/3 : ℕ) : ℤ) = 10+((2^(2*j+1):ℕ):ℤ) := by
      exact_mod_cast hval j
    simp only [Nat.cast_ofNat,hm,hA]
    rw [hz]
    change (10:ℤ)+((2^(2*j+1):ℕ):ℤ) ≡ 10 [ZMOD ((2^e:ℕ):ℤ)]
    have hd := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega : e ≤ 2*j+1))
    simpa only [add_zero] using
      ((Int.modEq_iff_dvd.mpr (by simpa only [zero_sub,Int.dvd_neg] using hd) :
        ((2^(2*j+1):ℕ):ℤ) ≡ 0 [ZMOD ((2^e:ℕ):ℤ)]).add_left 10)


end PrimaryPowerPeriods

section SeedAmplification

private theorem tailBase_add_firstRowSum_modEq_zero (μ : YoungDiagram) {m : ℕ}
    (hm : m ∣ subdiagramCount μ) : tailBase μ + firstRowSum μ ≡ 0 [MOD m] := by
  apply (Nat.modEq_zero_iff_dvd.mpr ?_).of_dvd hm
  obtain h := subdiagramCount_prependRow_add_firstRowSum μ (tailWidth_le μ)
  change tailBase μ + firstRowSum μ = _ at h
  rw [h]
  exact dvd_mul_left _ _

private theorem tailBase_agrees_at_seed_period (R : ResidueProfile) {μ μ₀ : YoungDiagram}
    (hseed : profileMatches R μ₀) (hperiod : subdiagramCount μ₀ ∣ subdiagramCount μ)
    (hrow : firstRowSum μ ≡ firstRowSum μ₀ [MOD subdiagramCount μ₀]) :
    tailBase μ ≡ R.value (subdiagramCount μ) [MOD subdiagramCount μ₀] := by
  let q := subdiagramCount μ₀
  have h₀ : tailBase μ₀ ≡ R.value q [MOD q] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (R.value_lt _ (count_pos μ₀)), q, profileMatches] using hseed
  have hvalue := profile_value_modEq_of_dvd R (count_pos μ) (count_pos μ₀) hperiod
  have hleft := (tailBase_add_firstRowSum_modEq_zero μ hperiod).trans
    (tailBase_add_firstRowSum_modEq_zero μ₀ dvd_rfl).symm
  exact ((Nat.ModEq.add_right_cancel hrow hleft).trans h₀).trans hvalue.symm

private theorem firstRowSum_prependRow_modEq_of_width_modEq (σ : YoungDiagram)
    {w v m : ℕ} (hw : σ.rowLen 0 ≤ w) (hv : σ.rowLen 0 ≤ v)
    (h : w ≡ v [MOD 2 * m]) :
    firstRowSum (prependRow w σ hw) ≡ firstRowSum (prependRow v σ hv) [MOD m] := by
  have he := (h.mul (h.add_right 1)).mul_right (subdiagramCount σ) |>.add_right (firstRowSum σ)
  rw [← firstRowSum_prependRow_moment σ hw, ← firstRowSum_prependRow_moment σ hv] at he
  exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    (Nat.ModEq.add_right_cancel' (firstRowSquareSum σ) he)

private theorem firstRowSum_transpose_prependRow_modEq_of_width_modEq (σ : YoungDiagram)
    {w v m : ℕ} (hw : σ.rowLen 0 ≤ w) (hv : σ.rowLen 0 ≤ v)
    (h : w ≡ v [MOD m]) :
    firstRowSum (prependRow w σ hw).transpose ≡ firstRowSum (prependRow v σ hv).transpose [MOD m] := by
  have he := (h.add_right 1).mul_right (subdiagramCount σ + firstRowSum σ.transpose)
  rw [← firstRowSum_transpose_prependRow_mixed_moment σ hw,
    ← firstRowSum_transpose_prependRow_mixed_moment σ hv] at he
  exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.add_right_cancel' (firstRowSum σ)
    (Nat.ModEq.add_right_cancel' (rowColumnMoment σ) he))

private theorem infinite_profile_matches_of_row_extension_seed
    (R : ResidueProfile) (σ : YoungDiagram) (c : ℕ) (z : ℤ) (hc : 0 < c)
    (transform : YoungDiagram → YoungDiagram)
    (hcount : ∀ μ, subdiagramCount (transform μ) = subdiagramCount μ)
    (hrow : ∀ {w v m : ℕ} (hw : σ.rowLen 0 ≤ w) (hv : σ.rowLen 0 ≤ v),
      w ≡ v [MOD c * m] →
      firstRowSum (transform (prependRow w σ hw)) ≡ firstRowSum (transform (prependRow v σ hv)) [MOD m])
    (hscaled : ∀ {w : ℕ} (hw : σ.rowLen 0 ≤ w), let μ := transform (prependRow w σ hw)
      ((c * subdiagramCount σ : ℕ) : ℤ) * (tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)])
    {v : ℕ} (hv : σ.rowLen 0 ≤ v)
    (hseed : profileMatches R (transform (prependRow v σ hv)))
    (h : ∀ B : ℕ, ∃ s : ℕ, B < s ∧
      s.Coprime ((c * subdiagramCount σ) * subdiagramCount (prependRow v σ hv)) ∧
      R.agreesAt (c * subdiagramCount σ) z s) :
    {μ : YoungDiagram | profileMatches R μ ∧
      subdiagramCount (prependRow v σ hv) ∣ subdiagramCount μ}.Infinite := by
  intro hf
  obtain ⟨B, hB⟩ := (hf.image subdiagramCount).bddAbove
  let L := subdiagramCount σ
  let d := c * L
  let μ₀ := transform (prependRow v σ hv)
  let q := subdiagramCount (prependRow v σ hv)
  have hq : 0 < q := count_pos _
  have hq₀ : subdiagramCount μ₀ = q := hcount _
  have hd : 0 < d := Nat.mul_pos hc (count_pos σ)
  let cutoff := (σ.rowLen 0 + 1) * L
  obtain ⟨s, hs, hs₁, hunit, ha⟩ :=
    profile_unbounded_agreesAt_period_one R d (d*q) (B+cutoff) z (Nat.mul_pos hd hq) h
  have hcop : s.Coprime (d*q) := Nat.coprime_of_mul_modEq_one 1 (by simpa only [Nat.mul_one] using hunit)
  obtain ⟨hsd, hsq⟩ := Nat.coprime_mul_iff_right.mp hcop
  let m := q*s
  have hlarge : B+cutoff < m := hs.trans_le (Nat.le_mul_of_pos_left s hq)
  have hmq₀ : m ≡ q [MOD (c*q)*L] := by
    have h' := (hunit.of_dvd (dvd_mul_right d q)).mul_left' q
    simpa only [d, m, mul_one, mul_left_comm q c L, mul_assoc] using h'
  have hqa : q + firstRowSum σ = (v+1)*L := subdiagramCount_prependRow_add_firstRowSum σ hv
  have hmodL : m ≡ q [MOD L] := hmq₀.of_dvd (dvd_mul_left L (c*q))
  have hdiv : L ∣ m + firstRowSum σ := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (hmodL.add_right _).trans (Nat.modEq_zero_iff_dvd.mpr (by rw [hqa]; exact dvd_mul_left _ _))
  have hfit : (σ.rowLen 0 + 1)*subdiagramCount σ ≤ m := by
    change cutoff ≤ m
    omega
  obtain ⟨w, hw, hμw⟩ := exists_prependRow_of_affine_period σ m hfit hdiv
  let μ := transform (prependRow w σ hw)
  have hμM : subdiagramCount μ = m := (hcount _).trans hμw
  have hwa := subdiagramCount_prependRow_add_firstRowSum σ hw
  change subdiagramCount (prependRow w σ hw) + firstRowSum σ = (w+1)*L at hwa
  rw [hμw] at hwa
  have hwidth : w ≡ v [MOD c*q] := by
    have hed := hmq₀.add_right (firstRowSum σ)
    rw [hwa, hqa] at hed
    exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.mul_right_cancel' (count_pos σ).ne' hed)
  have hleft : tailBase μ ≡ R.value m [MOD q] := by
    have hqdiv : subdiagramCount μ₀ ∣ subdiagramCount μ := by rw [hq₀, hμM]; exact dvd_mul_right q s
    have hsr : firstRowSum μ ≡ firstRowSum μ₀ [MOD subdiagramCount μ₀] := by
      rw [hq₀]
      exact hrow hw hv hwidth
    simpa only [hq₀, hμM] using tailBase_agrees_at_seed_period R (μ₀ := μ₀) hseed hqdiv hsr
  have hright : tailBase μ ≡ R.value m [MOD s] := by
    have hsdiv : s ∣ m := dvd_mul_left s q
    have hcast : (s : ℤ) ∣ (subdiagramCount μ : ℤ) := Int.natCast_dvd_natCast.mpr (hμM.symm ▸ hsdiv)
    have hμ := Int.ModEq.of_dvd hcast (hscaled hw)
    have htail : (d : ℤ) * (tailBase μ : ℤ) ≡ (d : ℤ) * (R.value s : ℤ) [ZMOD (s : ℤ)] :=
      hμ.trans ha.symm
    rw [← Int.natCast_mul, ← Int.natCast_mul, Int.natCast_modEq_iff] at htail
    exact (Nat.ModEq.cancel_left_of_coprime hsd htail).trans
      (profile_value_modEq_of_dvd R (Nat.zero_lt_of_lt hlarge) (Nat.zero_lt_of_lt hs₁) hsdiv).symm
  have hmatch : profileMatches R μ := by
    have he := Nat.mod_lcm hleft hright
    rw [hsq.symm.lcm_eq_mul] at he
    unfold Nat.ModEq at he
    rw [Nat.mod_eq_of_lt (R.value_lt _ (Nat.zero_lt_of_lt hlarge))] at he
    unfold profileMatches
    rwa [hμM]
  have hmember : μ ∈ {μ : YoungDiagram | profileMatches R μ ∧
      subdiagramCount (prependRow v σ hv) ∣ subdiagramCount μ} :=
    ⟨hmatch, hμM.symm ▸ dvd_mul_right q s⟩
  have hle := hB (Set.mem_image_of_mem subdiagramCount hmember)
  change subdiagramCount μ ≤ B at hle
  omega

/-- One matching tail extends to infinitely many when fresh moduli agree with
the fixed first-row variance. The seed period need not be coprime to the variance scale. -/
theorem infinite_profile_matches_of_variance_seed (R : ResidueProfile) (σ : YoungDiagram)
    {v : ℕ} (hv : σ.rowLen 0 ≤ v) (hseed : profileMatches R (prependRow v σ hv))
    (h : ∀ B : ℕ, ∃ s : ℕ, B < s ∧
      s.Coprime ((2 * subdiagramCount σ) * subdiagramCount (prependRow v σ hv)) ∧
      R.agreesAt (2 * subdiagramCount σ) (rowVarianceNumerator σ) s) :
    {μ : YoungDiagram | profileMatches R μ ∧
      subdiagramCount (prependRow v σ hv) ∣ subdiagramCount μ}.Infinite := by
  apply infinite_profile_matches_of_row_extension_seed R σ 2 (rowVarianceNumerator σ) (by decide)
    id (fun _ => rfl) (fun hw hv hm => firstRowSum_prependRow_modEq_of_width_modEq σ hw hv hm) ?_ hv hseed h
  intro w hw
  push_cast
  exact tailBase_prependRow_scaled_modEq σ hw

/-- One transposed matching tail extends to infinitely many when fresh moduli
agree with the row-column covariance of the fixed diagram. -/
theorem infinite_profile_matches_of_covariance_seed (R : ResidueProfile) (σ : YoungDiagram)
    {v : ℕ} (hv : σ.rowLen 0 ≤ v)
    (hseed : profileMatches R (prependRow v σ hv).transpose)
    (h : ∀ B : ℕ, ∃ s : ℕ, B < s ∧
      s.Coprime (subdiagramCount σ * subdiagramCount (prependRow v σ hv)) ∧
      R.agreesAt (subdiagramCount σ) (rowColumnCovarianceNumerator σ) s) :
    {μ : YoungDiagram | profileMatches R μ ∧
      subdiagramCount (prependRow v σ hv) ∣ subdiagramCount μ}.Infinite := by
  refine infinite_profile_matches_of_row_extension_seed R σ 1 (rowColumnCovarianceNumerator σ) (by decide)
    YoungDiagram.transpose subdiagramCount_transpose ?_ ?_ hv hseed ?_
  · intro w v m hw hv hm
    exact firstRowSum_transpose_prependRow_modEq_of_width_modEq σ hw hv (by simpa only [one_mul] using hm)
  · intro w hw
    simpa only [one_mul] using tailBase_transpose_prependRow_scaled_modEq σ hw
  · simpa only [one_mul] using h

end SeedAmplification

section FiniteRationalAgreement

private def sparseDigitPrefix (p : ℕ) : ℕ → ℕ
  | 0 => p.sqrt
  | k + 1 => sparseDigitPrefix p k + p ^ (2 ^ k)

private theorem sparseDigitPrefix_lt (p k : ℕ) (hp : 1 < p) :
    sparseDigitPrefix p k < p ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [sparseDigitPrefix, pow_zero, pow_one]
    by_contra! h
    have hs := Nat.sqrt_le p
    have hp' := Nat.mul_le_mul h h
    nlinarith
  | succ k ih =>
    let x := p ^ (2 ^ k)
    have hx : 1 < x := one_lt_pow₀ hp (by positivity)
    have hmul : 2 * x ≤ x * x := Nat.mul_le_mul_right x (by omega)
    rw [sparseDigitPrefix, pow_succ (2 : ℕ), pow_mul, pow_two]
    change sparseDigitPrefix p k + x < x * x
    omega

private theorem sparseDigitPrefix_modEq (p : ℕ) {i j : ℕ} (hij : i ≤ j) :
    sparseDigitPrefix p j ≡ sparseDigitPrefix p i [MOD p ^ (2 ^ i)] := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ j hij ih =>
    have hpow : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
    have hm : p ^ (2 ^ j) ≡ 0 [MOD p ^ (2 ^ i)] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow p hpow)
    exact ((by
      simpa only [sparseDigitPrefix, add_zero] using hm.add_left (sparseDigitPrefix p j) :
      sparseDigitPrefix p (j + 1) ≡ sparseDigitPrefix p j [MOD p ^ (2 ^ i)])).trans ih

open Filter in
private theorem exists_profile_of_prime_chains (E residue : ℕ → ℕ → ℕ)
    (hmono : ∀ p : ℕ, p.Prime → Monotone (E p))
    (hbound : ∀ p : ℕ, p.Prime → ∀ k, residue p k < p ^ E p k)
    (hmod : ∀ p : ℕ, p.Prime → ∀ {i j : ℕ}, i ≤ j → residue p j ≡ residue p i [MOD p ^ E p i]) :
    ∃ R : ResidueProfile, ∀ p : ℕ, p.Prime → ∀ k, R.value (p ^ E p k) = residue p k := by
  classical
  let P (k : ℕ) := (Finset.range (k + 1)).filter Nat.Prime
  have hcrt (k : ℕ) : ∃ n : ℕ, ∀ p ∈ P k, n ≡ residue p k [MOD p ^ E p k] := by
    have hP (p : ℕ) (hp : p ∈ P k) : p.Prime := (Finset.mem_filter.mp hp).2
    let hne : ∀ p ∈ P k, p ^ E p k ≠ 0 := fun p hp => pow_ne_zero _ (hP p hp).ne_zero
    have hc : Set.Pairwise (↑(P k) : Set ℕ) (fun p q => (p ^ E p k).Coprime (q ^ E q k)) := by
      intro p hp q hq hpq
      have h := (hP p hp).coprime_iff_not_dvd.mpr fun hh => hpq (((Nat.dvd_prime (hP q hq)).mp hh).resolve_left (hP p hp).ne_one)
      exact (h.pow_left _).pow_right _
    exact ⟨_, (Nat.chineseRemainderOfFinset (fun p => residue p k)
      (fun p => p ^ E p k) (P k) hne hc).property⟩
  choose n hn using hcrt
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (Filter.map n atTop)
  obtain ⟨R, hR⟩ := exists_profile_eventually U
  refine ⟨R, fun p hp k => ?_⟩
  let M := p ^ E p k
  have hpos : 0 < M := pow_pos hp.pos _
  have hh : ∀ᶠ j : ℕ in atTop, n j % M = residue p k := by
    filter_upwards [eventually_ge_atTop (max p k)] with j hj
    have hmem : p ∈ P j := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left p k).trans hj)), hp⟩
    have hk := (le_max_right p k).trans hj
    have hm := (hn j p hmem).of_dvd (Nat.pow_dvd_pow p (hmono p hp hk))
    have he := hm.trans (hmod p hp hk)
    exact (show n j % M = residue p k % M from he).trans
      (Nat.mod_eq_of_lt (hbound p hp k))
  have hm : ∀ᶠ x : ℕ in Filter.map n atTop, x % M = residue p k := Filter.eventually_map.mpr hh
  have hu : ∀ᶠ x : ℕ in (U : Filter ℕ), x % M = residue p k := hm.filter_mono hU
  obtain ⟨x, hx, hy⟩ := (hu.and (hR M hpos)).exists
  exact hy.symm.trans hx

private theorem exists_profile_with_sparse_prime_digits :
    ∃ R : ResidueProfile, ∀ p : ℕ, p.Prime → ∀ k,
      R.value (p ^ (2 ^ k)) = sparseDigitPrefix p k :=
  exists_profile_of_prime_chains (fun _ k => 2 ^ k) sparseDigitPrefix
    (fun _ _ _ _ h => Nat.pow_le_pow_right (by decide) h)
    (fun p hp k => sparseDigitPrefix_lt p k hp.one_lt)
    (fun p _ _ _ h => sparseDigitPrefix_modEq p h)

private theorem profile_agreesAt_false_of_lt_difference (R : ResidueProfile) (a m : ℕ) (z : ℤ)
    (h₀ : 0 < (a : ℤ) * (R.value m : ℤ) - z)
    (h₁ : (a : ℤ) * (R.value m : ℤ) - z < (m : ℤ)) : ¬ R.agreesAt a z m := by
  intro he
  have hdiv := Int.modEq_iff_dvd.mp he.symm
  have hh := Int.emod_eq_zero_of_dvd hdiv
  rw [Int.emod_eq_of_lt h₀.le h₁] at hh
  omega

private theorem sparse_profile_avoids_large_primes (R : ResidueProfile)
    (a : ℕ) (ha : 0 < a) (z : ℤ) {p : ℕ} (_hp : p.Prime)
    (hR : ∀ k, R.value (p ^ (2 ^ k)) = sparseDigitPrefix p k)
    (hlarge : (a + z.natAbs + 2)^2 < p) : ¬ R.agreesAt a z p := by
  have hs : R.value p = p.sqrt := by
    simpa only [pow_zero, pow_one, sparseDigitPrefix] using hR 0
  have hlow : a + z.natAbs + 2 ≤ p.sqrt := Nat.le_sqrt'.mpr hlarge.le
  have hsquare : p.sqrt * p.sqrt ≤ p := Nat.sqrt_le p
  have hza : -(z.natAbs : ℤ) ≤ z ∧ z ≤ (z.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    exact ⟨neg_abs_le z, le_abs_self z⟩
  have ha' : 1 ≤ (a : ℤ) := by exact_mod_cast ha
  have hlow' : (a : ℤ) + (z.natAbs : ℤ) + 2 ≤ (p.sqrt : ℤ) := by exact_mod_cast hlow
  have hsquare' : (p.sqrt : ℤ) * (p.sqrt : ℤ) ≤ (p : ℤ) := by exact_mod_cast hsquare
  apply profile_agreesAt_false_of_lt_difference
  · rw [hs]
    have hmul : (p.sqrt : ℤ) ≤ (a : ℤ) * p.sqrt := by nlinarith
    linarith [hza.2]
  · rw [hs]
    have hmul : ((a : ℤ) + 1) * (p.sqrt : ℤ) ≤ (p.sqrt : ℤ) * p.sqrt := by nlinarith
    linarith [hza.1]

private theorem sparse_profile_avoids_a_power (R : ResidueProfile)
    (a : ℕ) (ha : 0 < a) (z : ℤ) {p : ℕ} (hp : p.Prime)
    (hR : ∀ k, R.value (p ^ (2 ^ k)) = sparseDigitPrefix p k) : ∃ e, ¬ R.agreesAt a z (p ^ e) := by
  let k := 2*a + z.natAbs + 2
  let x := p ^ (2 ^ k)
  let y := sparseDigitPrefix p (k+1)
  have hx : k < x := (Nat.lt_pow_self (by decide : 1 < 2)).trans (Nat.lt_pow_self hp.one_lt)
  have hy : x ≤ y ∧ y < 2*x := by
    have hc := sparseDigitPrefix_lt p k hp.one_lt
    dsimp only [y, sparseDigitPrefix, x]
    change p ^ (2 ^ k) ≤ sparseDigitPrefix p k + p ^ (2 ^ k) ∧
      sparseDigitPrefix p k + p ^ (2 ^ k) < 2 * p ^ (2 ^ k)
    omega
  have he : p ^ (2 ^ (k+1)) = x*x := by dsimp only [x]; rw [pow_succ (2 : ℕ), pow_mul, pow_two]
  have heq : R.value (p ^ (2 ^ (k+1))) = y := hR (k+1)
  have hxa : (2*a : ℤ) + (z.natAbs : ℤ) + 2 < (x : ℤ) := by
    exact_mod_cast (show 2*a + z.natAbs + 2 < x from hx)
  have hza : -(z.natAbs : ℤ) ≤ z ∧ z ≤ (z.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    exact ⟨neg_abs_le z, le_abs_self z⟩
  have ha' : 1 ≤ (a : ℤ) := by exact_mod_cast ha
  have hy₀ : (x : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy.1
  have hy₁ : (y : ℤ) < 2*(x : ℤ) := by exact_mod_cast hy.2
  refine ⟨2 ^ (k+1), profile_agreesAt_false_of_lt_difference R a _ z ?_ ?_⟩
  · rw [heq]
    have hmul : (y : ℤ) ≤ (a : ℤ) * y := by nlinarith
    linarith [hza.2]
  · rw [heq, he, Int.natCast_mul]
    have hmul : (a : ℤ) * y ≤ (a : ℤ) * (2*(x : ℤ)) := by nlinarith
    have hmul' : ((2*a : ℤ) + 1)*(x : ℤ) ≤ (x : ℤ)*(x : ℤ) := by nlinarith
    linarith [hza.1]

private theorem finite_agreement_of_prime_avoidance (R : ResidueProfile) (a B : ℕ) (z : ℤ)
    (hlargePrime : ∀ p : ℕ, p.Prime → B < p → ¬ R.agreesAt a z p)
    (hpower : ∀ p : ℕ, p.Prime → ∃ e, ¬ R.agreesAt a z (p ^ e)) :
    {m : ℕ | 0 < m ∧ R.agreesAt a z m}.Finite := by
  classical
  let P := (Finset.range (B + 1)).filter Nat.Prime
  have hae (p : ℕ) : ∃ e, p.Prime → ¬ R.agreesAt a z (p ^ e) := by
    by_cases hp : p.Prime
    · obtain ⟨e, he⟩ := hpower p hp
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose e he using hae
  refine (Set.finite_le_nat (∏ p ∈ P, p ^ e p)).subset ?_
  rintro m ⟨hm, hmatch⟩
  have hP : m.primeFactors ⊆ P := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hp'⟩
    by_contra! hlarge
    have hb := hlargePrime p hp' hlarge
    exact hb (profile_agreesAt_of_dvd R hm hp'.pos (Nat.dvd_of_mem_primeFactors hp) hmatch)
  have heq : (∏ p ∈ P, p ^ m.factorization p) = m := by
    have hfact := Nat.prod_factorization_pow_eq_self hm.ne'
    change (∏ p ∈ m.factorization.support, p ^ m.factorization p) = m at hfact
    rw [Nat.support_factorization] at hfact
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply (Finset.prod_subset hP ?_).symm
        intro p _ hp
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
        rw [hp, pow_zero]
      _ = m := hfact
  change m ≤ _
  rw [← heq]
  apply Finset.prod_le_prod'
  intro p hp
  by_cases hpm : p ∈ m.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hpm
    have hlt : m.factorization p < e p := by
      by_contra! hge
      have hd := (hpp.pow_dvd_iff_le_factorization hm.ne').mpr hge
      exact he p hpp (profile_agreesAt_of_dvd R hm (pow_pos hpp.pos _) hd hmatch)
    exact Nat.pow_le_pow_right hpp.pos hlt.le
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpm
    rw [hpm, pow_zero]
    exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos

/-- One compatible profile agrees with each fixed fraction at only finitely many
positive moduli. The bound may depend on the fraction. -/
theorem exists_profile_with_finite_rational_agreement :
    ∃ R : ResidueProfile, ∀ (a : ℕ) (z : ℤ), 0 < a →
      {m : ℕ | 0 < m ∧ R.agreesAt a z m}.Finite := by
  classical
  obtain ⟨R, hR⟩ := exists_profile_with_sparse_prime_digits
  refine ⟨R, fun a z ha => ?_⟩
  exact finite_agreement_of_prime_avoidance R a ((a + z.natAbs + 2)^2) z
    (fun _ hp h => sparse_profile_avoids_large_primes R a ha z hp (hR _ hp) h)
    (fun _ hp => sparse_profile_avoids_a_power R a ha z hp (hR _ hp))

end FiniteRationalAgreement

section VaryingDyadicTails

private theorem exists_hook_at_dyadic_refinement (e r k : ℕ) :
    ∃ e' r' : ℕ, e < e' ∧ r' ≡ r [MOD 2^e] ∧ k < r' ∧ (k+1)*(r'+1) < 2^e' ∧
      ∃ μ : YoungDiagram, subdiagramCount μ = 2^e' ∧ tailMatches μ r' := by
  let r' := r+(k+1)*2^e
  have hp : 0 < (2:ℕ)^e := by positivity
  have hk : k < r' := by dsimp [r']; nlinarith
  have hr : 0 < r' := Nat.zero_lt_of_lt hk
  let w := 2*r'-1
  have hw : 0 < w := by dsimp [w]; omega
  have hc : (2:ℕ).Coprime w := by
    apply Nat.coprime_two_left.mpr
    refine ⟨r'-1, ?_⟩
    dsimp [w]
    omega
  let N := e+(k+1)*(r'+1)+1
  let e' := w.totient*N
  have hN : N ≤ e' := by
    have h := Nat.mul_le_mul_right N (Nat.totient_pos.mpr hw)
    simpa [e'] using h
  have hlarge : (k+1)*(r'+1) < (2:ℕ)^e' := by
    have h : e' < (2:ℕ)^e' := Nat.lt_pow_self (by decide)
    dsimp only [N] at hN
    omega
  have hlt : e < e' := by dsimp only [N] at hN; omega
  have hm : (2:ℕ)^e' ≡ 1 [MOD w] := by
    dsimp only [e']
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow N
  have h₂ : 1 < (2:ℕ)^e' := one_lt_pow₀ (by decide) (by omega)
  have hd : (2*r'-1) ∣ (2:ℕ)^e'-1 := (Nat.modEq_iff_dvd' h₂.le).mp hm.symm
  let R := integerResidueProfile (r' : ℤ)
  have hR (m : ℕ) : R.value m = r' % m := by
    simp only [R, integerResidueProfile, ← Int.natCast_mod, Int.toNat_natCast]
  obtain ⟨μ, hμ, hmatch⟩ := exists_matching_hook_of_integer_period R h₂ hr hd (hR _)
  have htail : tailMatches μ r' := by
    simpa only [profileMatches, hR, tailMatches, Nat.ModEq] using hmatch
  refine ⟨e', r', hlt, ?_, hk, hlarge, μ, hμ, htail⟩
  unfold r'
  simp [Nat.ModEq, Nat.add_mod]

/-- Every dyadic residue class contains a compatible profile with infinitely many
complete matches at powers of two, and only finitely many agreement moduli for
each fixed fraction. -/
theorem exists_dyadic_profile_with_infinite_matches_and_finite_rational_agreement (e r : ℕ) :
    ∃ R : ResidueProfile, R.value (2^e) = r % (2^e) ∧
      {μ : YoungDiagram | (∃ j : ℕ, subdiagramCount μ = 2^j) ∧ profileMatches R μ}.Infinite ∧
      ∀ (a : ℕ) (z : ℤ), 0 < a → {m : ℕ | 0 < m ∧ R.agreesAt a z m}.Finite := by
  classical
  choose exponent value hnext using exists_hook_at_dyadic_refinement
  let stage : ℕ → ℕ × ℕ := Nat.rec (e, r%(2^e)) fun k u =>
    (exponent u.1 u.2 k, value u.1 u.2 k)
  let E (k : ℕ) := (stage k).1
  let A (k : ℕ) := (stage k).2
  have hstep (k : ℕ) : E k < E (k+1) ∧ A (k+1) ≡ A k [MOD 2^(E k)] ∧
      k < A (k+1) ∧ (k+1)*(A (k+1)+1) < 2^(E (k+1)) ∧
      ∃ μ : YoungDiagram, subdiagramCount μ = 2^(E (k+1)) ∧ tailMatches μ (A (k+1)) :=
    hnext (E k) (A k) k
  have hmono : StrictMono E := strictMono_nat_of_lt_succ fun k => (hstep k).1
  have hsmall (k : ℕ) : A k < 2^(E k) := by
    cases k with
    | zero => exact Nat.mod_lt _ (by positivity)
    | succ k =>
      have h := (hstep k).2.2.2.1
      have hh : A (k+1)+1 ≤ (k+1)*(A (k+1)+1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      exact (Nat.lt_succ_self _).trans (hh.trans_lt h)
  have hcompat {i j : ℕ} (hij : i ≤ j) : A j ≡ A i [MOD 2^(E i)] := by
    induction j, hij using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ j hij ih =>
      exact (((hstep j).2.1).of_dvd (Nat.pow_dvd_pow _ (hmono.monotone hij))).trans ih
  let exp (p k : ℕ) := if p = 2 then E k else 2^k
  let pref (p k : ℕ) := if p = 2 then A k else sparseDigitPrefix p k
  have hE (p : ℕ) (_ : p.Prime) : Monotone (exp p) := by
    intro i j h
    by_cases hp : p = 2
    · simpa only [exp, if_pos hp] using hmono.monotone h
    · simpa only [exp, if_neg hp] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  have hbound (p : ℕ) (hp : p.Prime) (k : ℕ) : pref p k < p^exp p k := by
    by_cases hp2 : p = 2
    · subst p
      simpa only [pref, exp, if_pos rfl] using hsmall k
    · simpa only [pref, exp, if_neg hp2] using sparseDigitPrefix_lt p k hp.one_lt
  have hmod (p : ℕ) (_ : p.Prime) {i j : ℕ} (h : i ≤ j) : pref p j ≡ pref p i [MOD p^exp p i] := by
    by_cases hp : p = 2
    · subst p
      simpa only [pref, exp, if_pos rfl] using hcompat h
    · simpa only [pref, exp, if_neg hp] using sparseDigitPrefix_modEq p h
  obtain ⟨R, hR⟩ := exists_profile_of_prime_chains exp pref hE hbound hmod
  have htwo (k : ℕ) : R.value (2^(E k)) = A k := by
    simpa only [exp, pref, if_pos rfl] using hR 2 Nat.prime_two k
  have hodd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
      R.value (p^(2^k)) = sparseDigitPrefix p k := by
    simpa only [exp, pref, if_neg hp2] using hR p hp k
  refine ⟨R, htwo 0, ?_, ?_⟩
  · intro hf
    obtain ⟨B, hB⟩ := (hf.image subdiagramCount).bddAbove
    have hgrowth (k : ℕ) : k ≤ E k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => have ht := (hstep k).1; omega
    obtain ⟨μ, hperiod, htail⟩ := (hstep B).2.2.2.2
    have hmatch : profileMatches R μ := by
      change tailBase μ % subdiagramCount μ = A (B+1) % subdiagramCount μ at htail
      rw [hperiod, Nat.mod_eq_of_lt (hsmall (B+1))] at htail
      unfold profileMatches
      rwa [hperiod, htwo (B+1)]
    have hl := hB (Set.mem_image_of_mem subdiagramCount ⟨⟨_, hperiod⟩, hmatch⟩)
    change subdiagramCount μ ≤ B at hl
    rw [hperiod] at hl
    have hg : B+1 < (2:ℕ)^(E (B+1)) :=
      (hgrowth _).trans_lt (Nat.lt_pow_self (by decide))
    omega
  · intro a z ha
    let B := (a+z.natAbs+2)^2
    apply finite_agreement_of_prime_avoidance R a B z
    · intro p hp hpB
      have hB : 2 ≤ B :=
        (by decide : 2 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left (by omega : 2 ≤ a+z.natAbs+2) 2)
      exact sparse_profile_avoids_large_primes R a ha z hp (hodd p hp (by omega)) hpB
    · intro p hp
      by_cases hp2 : p = 2
      · subst p
        let k := max a z.natAbs
        have ha' : (1:ℤ) ≤ (a:ℤ) := by exact_mod_cast ha
        have hl : k < A (k+1) := (hstep k).2.2.1
        have hi : (k+1)*(A (k+1)+1) < (2:ℕ)^(E (k+1)) := (hstep k).2.2.2.1
        have hk₁ : a ≤ k := le_max_left _ _
        have hk₂ : z.natAbs ≤ k := le_max_right _ _
        have hza : -(z.natAbs : ℤ) ≤ z ∧ z ≤ (z.natAbs : ℤ) := by
          rw [Int.natCast_natAbs]
          exact ⟨neg_abs_le z, le_abs_self z⟩
        have hl' : (k:ℤ) < (A (k+1):ℤ) := by exact_mod_cast hl
        have hi' : ((k:ℤ)+1)*((A (k+1):ℤ)+1) < ((2^(E (k+1)) : ℕ):ℤ) := by exact_mod_cast hi
        have hk₁' : (a:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk₁
        have hk₂' : (z.natAbs:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk₂
        refine ⟨E (k+1), profile_agreesAt_false_of_lt_difference R a _ z ?_ ?_⟩
        · rw [htwo (k+1)]
          have hmul : (A (k+1):ℤ) ≤ (a:ℤ)*A (k+1) := by nlinarith
          linarith [hza.2]
        · rw [htwo (k+1)]
          have hmul : (a:ℤ)*A (k+1) ≤ (k:ℤ)*A (k+1) := by nlinarith
          nlinarith [hza.1]
      · exact sparse_profile_avoids_a_power R a ha z hp (hodd p hp hp2)

end VaryingDyadicTails

section AffinePrimeChanges

private theorem exists_profile_componentwise_affine (R : ResidueProfile) (b c : ℕ → ℕ) :
    ∃ S : ResidueProfile, ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      S.value (p^e) ≡ b p + c p * R.value (p^e) [MOD p^e] := by
  let digits (p k : ℕ) := (b p + c p * R.value (p^k)) % p^k
  have hbound (p : ℕ) (hp : p.Prime) (k : ℕ) : digits p k < p^k :=
    Nat.mod_lt _ (pow_pos hp.pos _)
  have hmod (p : ℕ) (hp : p.Prime) {i j : ℕ} (h : i ≤ j) : digits p j ≡ digits p i [MOD p^i] := by
    let hm := Nat.pow_dvd_pow p h
    have he := profile_value_modEq_of_dvd R (pow_pos hp.pos j) (pow_pos hp.pos i) hm
    exact ((Nat.mod_modEq _ _).of_dvd hm).trans
      (((he.mul_left (c p)).add_left (b p)).trans (Nat.mod_modEq _ _).symm)
  obtain ⟨S, hS⟩ := exists_profile_of_prime_chains (fun _ k => k) digits (fun _ _ => monotone_id) hbound hmod
  refine ⟨S, fun p hp k => ?_⟩
  rw [hS p hp k]
  exact Nat.mod_modEq _ _

private theorem scaled_agreement_of_affine_prime_component (R S : ResidueProfile)
    (a b c m : ℕ) (z : ℤ) (h : S.value m ≡ b + c * R.value m [MOD m])
    (he : S.agreesAt a z m) : R.agreesAt (a*c) (z-(a:ℤ)*(b:ℤ)) m := by
  have hcast := Int.natCast_modEq_iff.mpr h
  push_cast at hcast
  have hscaled := ((hcast.mul_left (a:ℤ)).symm.trans he).add_right (-((a:ℤ)*b))
  unfold ResidueProfile.agreesAt
  push_cast
  convert hscaled using 1 <;> ring

private theorem exists_prime_power_disagreement_of_finite_agreement (R : ResidueProfile)
    (p a : ℕ) (z : ℤ) (hp : p.Prime)
    (h : {m : ℕ | 0 < m ∧ R.agreesAt a z m}.Finite) : ∃ e, ¬ R.agreesAt a z (p^e) := by
  obtain ⟨B, hB⟩ := h.bddAbove
  refine ⟨B, fun he => ?_⟩
  exact (not_le_of_gt (Nat.lt_pow_self hp.one_lt)) (hB ⟨pow_pos hp.pos B, he⟩)

private theorem modEq_of_factorization_agreement {u v m : ℕ} (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, u ≡ v [MOD p^m.factorization p]) : u ≡ v [MOD m] := by
  apply Nat.modEq_iff_dvd.mpr
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  let d := ((v:ℤ) - (u:ℤ)).natAbs
  by_cases hd : d = 0
  · rw [show ((v:ℤ)-(u:ℤ)).natAbs = 0 from hd]
    exact dvd_zero _
  apply (Nat.factorization_le_iff_dvd hm.ne' hd).mp
  intro p
  by_cases hp : p ∈ m.primeFactors
  · have hprime := Nat.prime_of_mem_primeFactors hp
    have hdv := Int.natAbs_dvd_natAbs.mpr (h p hp).dvd
    rw [Int.natAbs_natCast] at hdv
    exact (hprime.pow_dvd_iff_le_factorization hd).mp hdv
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    rw [hp]
    exact Nat.zero_le _

/-- Every prescribed residue class contains a profile with infinitely many
complete matches at powers of two and only finitely many agreement moduli
for each fixed rational number. -/
theorem exists_profile_in_any_residue_class_with_infinite_dyadic_matches (m r : ℕ) (hm : 0 < m) :
    ∃ S : ResidueProfile, S.value m = r % m ∧
      {μ : YoungDiagram | (∃ j : ℕ, subdiagramCount μ = 2^j) ∧ profileMatches S μ}.Infinite ∧
      ∀ (a : ℕ) (z : ℤ), 0 < a → {n : ℕ | 0 < n ∧ S.agreesAt a z n}.Finite := by
  obtain ⟨R, hR, hinf, hfinite⟩ :=
    exists_dyadic_profile_with_infinite_matches_and_finite_rational_agreement (m.factorization 2) r
  let b (p : ℕ) := if p ≠ 2 ∧ p ∣ m then r else 0
  let c (p : ℕ) := if p ≠ 2 ∧ p ∣ m then m else 1
  have hc (p : ℕ) : 0 < c p := by dsimp [c]; split <;> omega
  obtain ⟨S, hS⟩ := exists_profile_componentwise_affine R b c
  have htwo (k : ℕ) : S.value (2^k) = R.value (2^k) := by
    have he : S.value (2^k) ≡ R.value (2^k) [MOD 2^k] := by
      simpa [b,c] using hS 2 Nat.prime_two k
    have hp : 0 < (2:ℕ)^k := by positivity
    change S.value (2^k) % 2^k = R.value (2^k) % 2^k at he
    rwa [Nat.mod_eq_of_lt (S.value_lt _ hp), Nat.mod_eq_of_lt (R.value_lt _ hp)] at he
  refine ⟨S, ?_, ?_, ?_⟩
  · have hadd : S.value m ≡ r [MOD m] := by
      apply modEq_of_factorization_agreement hm
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      let k := m.factorization p
      have hpow : p^k ∣ m := (hp'.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl
      have hcompat := profile_value_modEq_of_dvd S hm (pow_pos hp'.pos k) hpow
      refine hcompat.trans ?_
      by_cases hp2 : p = 2
      · subst p
        rw [htwo k, hR]
        exact Nat.mod_modEq _ _
      · have he : S.value (p^k) ≡ r + m * R.value (p^k) [MOD p^k] := by
          simpa [b,c,hp2,Nat.dvd_of_mem_primeFactors hp] using hS p hp' k
        have hzero : m * R.value (p^k) ≡ 0 [MOD p^k] :=
          Nat.modEq_zero_iff_dvd.mpr (hpow.trans (dvd_mul_right _ _))
        exact he.trans (by simpa only [add_zero] using hzero.add_left r)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (S.value_lt m hm)] using hadd
  · apply hinf.mono
    rintro μ ⟨⟨j, hj⟩, hmatch⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    unfold profileMatches at hmatch ⊢
    rwa [hj, htwo j, ← hj]
  · intro a z ha
    obtain ⟨B, hB⟩ := (hfinite a z ha).bddAbove
    apply finite_agreement_of_prime_avoidance S a (max B m) z
    · intro p hp hlarge he
      have hpd : ¬ p ∣ m := fun hp' =>
        (not_le_of_gt ((le_max_right B m).trans_lt hlarge)) (Nat.le_of_dvd hm hp')
      have hpoint : S.value p ≡ 0 + 1 * R.value p [MOD p] := by
        simpa [b,c,hpd] using hS p hp 1
      have hq := scaled_agreement_of_affine_prime_component R S a 0 1 p z hpoint he
      have hq' : R.agreesAt a z p := by simpa only [mul_one, Int.natCast_zero, mul_zero, sub_zero] using hq
      exact (not_le_of_gt ((le_max_left B m).trans_lt hlarge)) (hB ⟨hp.pos, hq'⟩)
    · intro p hp
      obtain ⟨e, he⟩ := exists_prime_power_disagreement_of_finite_agreement R p (a*c p)
        (z-(a:ℤ)*(b p:ℤ)) hp (hfinite _ _ (Nat.mul_pos ha (hc p)))
      exact ⟨e, fun hs => he (scaled_agreement_of_affine_prime_component R S a (b p) (c p) _ z (hS p hp e) hs)⟩

end AffinePrimeChanges

section FixedAnchorObstruction

private theorem finite_matched_tails_of_finite_scaled_agreement (R : ResidueProfile) (a : ℕ) (z : ℤ)
    (hf : {m : ℕ | 0 < m ∧ R.agreesAt a z m}.Finite) :
    {μ : YoungDiagram | profileMatches R μ ∧
      (a : ℤ) * (tailBase μ : ℤ) ≡ z [ZMOD (subdiagramCount μ : ℤ)]}.Finite := by
  refine (hf.biUnion fun m _ => subdiagramCount_fiber_finite m).subset ?_
  rintro μ ⟨hmatch, hscaled⟩
  let m := subdiagramCount μ
  have hm : 0 < m := count_pos μ
  have he : tailBase μ ≡ R.value m [MOD m] := by
    change tailBase μ % m = R.value m % m
    rw [Nat.mod_eq_of_lt (R.value_lt m hm)]
    exact hmatch
  have hcast := (Int.natCast_modEq_iff.mpr he).mul_left (a : ℤ)
  have hr : R.agreesAt a z m := hcast.symm.trans hscaled
  exact Set.mem_iUnion₂.mpr ⟨m, ⟨hm, hr⟩, rfl⟩

private theorem exists_prepend_of_fixed_lower_diagram {μ σ : YoungDiagram} (h : dropFirstRow μ = σ) :
    ∃ hw : σ.rowLen 0 ≤ μ.rowLen 0, prependRow (μ.rowLen 0) σ hw = μ := by
  have hw : σ.rowLen 0 ≤ μ.rowLen 0 := h ▸ dropFirstRow_fits μ
  exact ⟨hw, (prependRow_congr hw (dropFirstRow_fits μ) h.symm rfl).trans (prepend_dropFirstRow rfl _)⟩

/-- There is one compatible profile for which each fixed lower diagram gives
only finitely many complete matches, in either orientation and with arbitrary period primes. -/
theorem exists_profile_with_finite_matches_at_each_fixed_lower_diagram :
    ∃ R : ResidueProfile, ∀ σ : YoungDiagram,
      {μ : YoungDiagram | profileMatches R μ ∧
        (dropFirstRow μ = σ ∨ dropFirstRow μ.transpose = σ)}.Finite := by
  obtain ⟨R, hR⟩ := exists_profile_with_finite_rational_agreement
  refine ⟨R, fun σ => ?_⟩
  let L := subdiagramCount σ
  have hL : 0 < L := count_pos σ
  let var := rowVarianceNumerator σ
  let cov := rowColumnCovarianceNumerator σ
  have hvar := finite_matched_tails_of_finite_scaled_agreement R (2*L) var
    (hR _ _ (Nat.mul_pos (by decide) hL))
  have hcov := finite_matched_tails_of_finite_scaled_agreement R L cov (hR _ _ hL)
  refine (hvar.union hcov).subset ?_
  rintro μ ⟨hmatch, hshape⟩
  rcases hshape with h | h
  · obtain ⟨hw, he⟩ := exists_prepend_of_fixed_lower_diagram h
    exact Or.inl ⟨hmatch, by
      have hs := tailBase_prependRow_scaled_modEq σ hw
      simpa only [var, L, he, Nat.cast_mul, Nat.cast_ofNat] using hs⟩
  · obtain ⟨hw, he⟩ := exists_prepend_of_fixed_lower_diagram h
    have he' : (prependRow (μ.transpose.rowLen 0) σ hw).transpose = μ := by
      rw [he, YoungDiagram.transpose_transpose]
    exact Or.inr ⟨hmatch, by simpa only [cov, L, he'] using tailBase_transpose_prependRow_scaled_modEq σ hw⟩

end FixedAnchorObstruction

section CountableTailFamilies

set_option maxHeartbeats 2000000 in
private theorem truncated_periodWeights_summable (S : ℕ → Set YoungDiagram)
    (hs : ∀ i : ℕ, Summable (tailFamily_periodWeight (S i))) :
    ∃ A : ℕ → Finset ℕ,
      (∀ m : ℕ, Summable fun i : ℕ => if m ∈ A i then 0 else tailFamily_periodWeight (S i) m) ∧
      Summable fun m : ℕ => ∑' i : ℕ, if m ∈ A i then 0 else tailFamily_periodWeight (S i) m := by
  classical
  let δ (i : ℕ) : ℝ := (1/2:ℝ)^i
  have hδ (i) : 0 < δ i := by dsimp [δ]; positivity
  have hδsum : Summable δ := summable_geometric_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have hex (i : ℕ) : ∃ A : Finset ℕ, ∀ B : Finset ℕ, Disjoint B A →
      (∑ m ∈ B, tailFamily_periodWeight (S i) m) < δ i := by
    obtain ⟨A, hA⟩ := summable_iff_vanishing_norm.mp (hs i) (δ i) (hδ i)
    refine ⟨A, fun B hB => ?_⟩
    have hnn : 0 ≤ ∑ m ∈ B, tailFamily_periodWeight (S i) m := by
      apply Finset.sum_nonneg
      intro m _
      unfold tailFamily_periodWeight
      positivity
    simpa only [Real.norm_of_nonneg hnn] using hA B hB
  choose A hA using hex
  let w (i m : ℕ) := if m ∈ A i then 0 else tailFamily_periodWeight (S i) m
  have hw (i m : ℕ) : 0 ≤ w i m := by
    dsimp only [w, tailFamily_periodWeight]
    split <;> positivity
  have hbound (i : ℕ) (B : Finset ℕ) : ∑ m ∈ B, w i m ≤ δ i := by
    let C := B.filter fun m => m ∉ A i
    have hdis : Disjoint C (A i) :=
      Finset.disjoint_left.mpr fun _ hm => (Finset.mem_filter.mp hm).2
    calc
      _ = ∑ m ∈ C, tailFamily_periodWeight (S i) m := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : m ∈ A i <;> simp only [w,hm,not_true_eq_false,not_false_eq_true,
          if_true,if_false]
      _ ≤ _ := (hA i C hdis).le
  have hf (i : ℕ) : Summable (w i) := summable_of_sum_le (hw i) (hbound i)
  have hsum (i : ℕ) : ∑' m, w i m ≤ δ i :=
    Real.tsum_le_of_sum_le (hw i) (hbound i)
  have hprod : Summable fun p : ℕ × ℕ => w p.1 p.2 :=
    (summable_prod_of_nonneg fun p => hw p.1 p.2).mpr
      ⟨hf, hδsum.of_nonneg_of_le (fun i => tsum_nonneg (hw i)) hsum⟩
  have hprod' : Summable fun p : ℕ × ℕ => w p.2 p.1 :=
    hprod.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have ht := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => w p.2 p.1)
    (fun p => hw p.2 p.1)).mp hprod'
  refine ⟨A, ?_, ?_⟩
  · intro m
    change Summable (w · m)
    exact ht.1 m
  · change Summable fun m => ∑' i, w i m
    exact ht.2

private theorem union_truncated_periodWeights_le (S : ℕ → Set YoungDiagram) (A : ℕ → Finset ℕ)
    (h : Summable fun m : ℕ => ∑' i : ℕ, if m ∈ A i then 0 else tailFamily_periodWeight (S i) m)
    (hf : ∀ m : ℕ, Summable fun i : ℕ => if m ∈ A i then 0 else tailFamily_periodWeight (S i) m) :
    Summable (tailFamily_periodWeight {μ | ∃ i : ℕ, μ ∈ S i ∧ subdiagramCount μ ∉ A i}) := by
  classical
  let U : Set YoungDiagram := {μ | ∃ i : ℕ, μ ∈ S i ∧ subdiagramCount μ ∉ A i}
  refine h.of_nonneg_of_le (fun m => by unfold tailFamily_periodWeight; positivity) fun m => ?_
  let T := (tailFamily_period_finite U m).toFinset
  have hchoose (μ : T) : ∃ i : ℕ, (μ : YoungDiagram) ∈ S i ∧ m ∉ A i := by
    obtain ⟨hU, hM⟩ := (tailFamily_period_finite U m).mem_toFinset.mp μ.property
    obtain ⟨i, hi, hAi⟩ := hU
    exact ⟨i, hi, hM ▸ hAi⟩
  choose k hk using hchoose
  let I := T.attach.image k
  let F (i : ℕ) : Finset YoungDiagram :=
    if m ∈ A i then ∅ else (tailFamily_period_finite (S i) m).toFinset
  have hsub : T ⊆ I.biUnion F := by
    intro μ hμ
    let x : T := ⟨μ, hμ⟩
    have hM : subdiagramCount μ = m := ((tailFamily_period_finite U m).mem_toFinset.mp hμ).2
    refine Finset.mem_biUnion.mpr ⟨k x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩, ?_⟩
    simp only [F, if_neg (hk x).2]
    exact (tailFamily_period_finite (S (k x)) m).mem_toFinset.mpr ⟨(hk x).1, hM⟩
  have hcard : T.card ≤ ∑ i ∈ I, (F i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hF (i : ℕ) : ((F i).card : ℝ)/(m:ℝ) =
      if m ∈ A i then 0 else tailFamily_periodWeight (S i) m := by
    by_cases hmem : m ∈ A i
    · simp [F,hmem]
    · simp only [F,if_neg hmem,tailFamily_periodWeight,
        Set.ncard_eq_toFinset_card _ (tailFamily_period_finite (S i) m)]
  calc
    _ = (T.card : ℝ)/(m:ℝ) := by
      rw [tailFamily_periodWeight, Set.ncard_eq_toFinset_card _ (tailFamily_period_finite U m)]
    _ ≤ (∑ i ∈ I, ((F i).card:ℝ))/(m:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = ∑ i ∈ I, if m ∈ A i then 0 else tailFamily_periodWeight (S i) m := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simpa only [div_eq_mul_inv] using hF i
    _ ≤ _ := (hf m).sum_le_tsum I (fun i _ => by
      unfold tailFamily_periodWeight
      split <;> positivity)

open Filter in
/-- A countable collection of summable families admits a single profile that
has only finitely many full-period matches in each family. -/
theorem exists_profile_finitely_many_matches_in_each_summable_family_with_residue
    (S : ℕ → Set YoungDiagram) (d r : ℕ) (hd : 0 < d)
    (hs : ∀ i : ℕ, Summable fun m : ℕ =>
      (Set.ncard {μ | μ ∈ S i ∧ subdiagramCount μ = m} : ℝ)/(m:ℝ)) :
    ∃ R : ResidueProfile, R.value d = r%d ∧ ∀ i : ℕ, {μ | μ ∈ S i ∧ profileMatches R μ}.Finite := by
  classical
  obtain ⟨A, hF,hA⟩ := truncated_periodWeights_summable S hs
  obtain ⟨R, hres, hR⟩ := exists_profile_finitely_many_matches_of_summable_periods_with_residue
    _ d r hd (union_truncated_periodWeights_le S A hA hF)
  refine ⟨R, hres, fun i => (hR.union ((A i).finite_toSet.biUnion
    (fun m _ => subdiagramCount_fiber_finite m))).subset ?_⟩
  rintro μ ⟨hμ, hm⟩
  by_cases h : subdiagramCount μ ∈ A i
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨subdiagramCount μ,h,rfl⟩)
  · exact Or.inl ⟨⟨i,hμ,h⟩,hm⟩

/-- A countable collection of summable families admits a single profile that
has only finitely many full-period matches in each family. -/
theorem exists_profile_finitely_many_matches_in_each_summable_family (S : ℕ → Set YoungDiagram)
    (hs : ∀ i : ℕ, Summable fun m : ℕ =>
      (Set.ncard {μ | μ ∈ S i ∧ subdiagramCount μ = m} : ℝ)/(m:ℝ)) :
    ∃ R : ResidueProfile, ∀ i : ℕ, {μ | μ ∈ S i ∧ profileMatches R μ}.Finite := by
  obtain ⟨R,_,hR⟩ := exists_profile_finitely_many_matches_in_each_summable_family_with_residue
    S 1 0 (by decide) hs
  exact ⟨R,hR⟩

end CountableTailFamilies

section BoundedHeightPeriods

private def cumulativeWidth {d : ℕ} (v : Fin d → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico i d, if hj : j < d then v ⟨j,hj⟩ else 0

private theorem cumulativeWidth_antitone {d : ℕ} (v : Fin d → ℕ) : Antitone (cumulativeWidth v) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_Ico.mpr ⟨hij.trans (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2⟩)
    (fun _ _ _ => Nat.zero_le _)

private theorem cumulativeWidth_succ {d : ℕ} (v : Fin d → ℕ) {i : ℕ} (hi : i < d) :
    cumulativeWidth v i = v ⟨i,hi⟩ + cumulativeWidth v (i+1) := by
  unfold cumulativeWidth
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  simp [hi]

private theorem cumulativeWidth_eq_zero {d : ℕ} (v : Fin d → ℕ) {i : ℕ} (hi : d ≤ i) :
    cumulativeWidth v i=0 := by
  unfold cumulativeWidth
  rw [Finset.Ico_eq_empty_of_le hi,Finset.sum_empty]

private def cumulativeDiagram {d : ℕ} (v : Fin d → ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn fun i : Fin d => cumulativeWidth v i) (by
    rw [List.sortedGE_iff_pairwise,List.pairwise_ofFn]
    exact fun _ _ hij => cumulativeWidth_antitone v hij.le)

private theorem cumulativeDiagram_rowLen {d : ℕ} (v : Fin d → ℕ) (i : ℕ) :
    (cumulativeDiagram v).rowLen i = cumulativeWidth v i := by
  by_cases hi : i < d
  · have hi' : i < (List.ofFn fun j : Fin d => cumulativeWidth v j).length := by simpa using hi
    unfold cumulativeDiagram
    rw [show (YoungDiagram.ofRowLens _ _).rowLen i =
        (List.ofFn fun j : Fin d => cumulativeWidth v j)[i]'hi' from
      YoungDiagram.rowLen_ofRowLens ⟨i,hi'⟩]
    simp
  · rw [cumulativeWidth_eq_zero v (by omega)]
    apply Nat.eq_zero_of_not_pos
    intro hp
    have hm : (i,0) ∈ cumulativeDiagram v := YoungDiagram.mem_iff_lt_rowLen.mpr hp
    unfold cumulativeDiagram at hm
    have hlen := (YoungDiagram.mem_ofRowLens.mp hm).1
    simp at hlen
    omega

/-- Each row allows an independent increment bounded by its width divided
by the number of rows. Cumulative increments form distinct subdiagrams. -/
theorem prod_div_rowLen_succ_le_subdiagramCount (μ : YoungDiagram) (d : ℕ) :
    (∏ i : Fin d, (μ.rowLen i / d + 1)) ≤ subdiagramCount μ := by
  classical
  let A := (i : Fin d) → Fin (μ.rowLen i / d + 1)
  let values (x : A) (i : Fin d) := (x i).val
  have hw (x : A) (i : ℕ) : cumulativeWidth (values x) i ≤ μ.rowLen i := by
    unfold cumulativeWidth
    have h₁ :
        (∑ j ∈ Finset.Ico i d, if hj : j < d then values x ⟨j,hj⟩ else 0)
          ≤ ∑ _ ∈ Finset.Ico i d, μ.rowLen i / d := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hij,hjd⟩ := Finset.mem_Ico.mp hj
      rw [dif_pos hjd]
      exact (Nat.le_of_lt_succ (x ⟨j,hjd⟩).isLt).trans
        (Nat.div_le_div_right (μ.rowLen_anti _ _ hij))
    have h₂ : (∑ _ ∈ Finset.Ico i d, μ.rowLen i / d) ≤ d * (μ.rowLen i / d) := by
      simp [Nat.card_Ico]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact h₁.trans (h₂.trans (by simpa [mul_comm] using Nat.div_mul_le_self (μ.rowLen i) d))
  let f (x : A) : Set.Iic μ :=
    ⟨cumulativeDiagram (values x), fun ⟨i,j⟩ hj =>
      YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hj).trans_le
        ((cumulativeDiagram_rowLen (values x) i).trans_le (hw x i)))⟩
  have hf : Function.Injective f := by
    intro x y he
    have h (i : ℕ) : cumulativeWidth (values x) i = cumulativeWidth (values y) i := by
      have z := congrArg (fun ν : Set.Iic μ => ν.val.rowLen i) he
      simpa only [f,cumulativeDiagram_rowLen] using z
    funext i
    apply Fin.ext
    have hi := h i
    rw [cumulativeWidth_succ _ i.isLt,cumulativeWidth_succ _ i.isLt,h (i+1)] at hi
    exact Nat.add_right_cancel hi
  let : Fintype (Set.Iic μ) := (subdiagrams_finite μ).fintype
  have hcard := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_eq_fintype_card (α := A), A, Fintype.card_pi, Fintype.card_fin,
    subdiagramCount, Nat.card_coe_set_eq] using hcard

end BoundedHeightPeriods

section BoundedHeightFibers

private theorem prod_rowLen_succ_le_scaled_count (μ : YoungDiagram) {d : ℕ} (hd : 0 < d) :
    (∏ i : Fin d, (μ.rowLen i + 1)) ≤ d^d * subdiagramCount μ := by
  have h (i : Fin d) : μ.rowLen i + 1 ≤ d*(μ.rowLen i/d+1) := by
    have hrem := Nat.mod_lt (μ.rowLen i) hd
    have he := Nat.mod_add_div (μ.rowLen i) d
    nlinarith only [hrem,he]
  calc
    _ ≤ ∏ i : Fin d, d*(μ.rowLen i/d+1) := Finset.prod_le_prod' (fun i _ => h i)
    _ = d^d * (∏ i : Fin d, (μ.rowLen i/d+1)) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := Nat.mul_le_mul_left _ (prod_div_rowLen_succ_le_subdiagramCount μ d)

private theorem rowLen_eq_zero_of_height_le (μ : YoungDiagram) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  exact (not_lt_of_ge hi) (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h))

private def lowerRowWidths (d : ℕ) (μ : YoungDiagram) (i : Fin d) : ℕ :=
  μ.rowLen i.succ

private theorem lowerRowWidths_injOn_period (d m : ℕ) :
    Set.InjOn (lowerRowWidths d)
      {μ : YoungDiagram | μ.colLen 0 ≤ d+1 ∧ subdiagramCount μ=m} := by
  rintro μ ⟨hμ, hμm⟩ ν ⟨hν, hνm⟩ he
  apply eq_of_dropFirstRow_eq_of_count_eq _ (hμm.trans hνm.symm)
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_dropFirstRow,mem_dropFirstRow,YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i<d
  · have h : μ.rowLen (i+1) = ν.rowLen (i+1) :=
      congrFun he (⟨i,hi⟩ : Fin d)
    rw [h]
  · rw [rowLen_eq_zero_of_height_le μ (by omega),rowLen_eq_zero_of_height_le ν (by omega)]

private theorem lowerRowProduct_pow_le (d m : ℕ) (μ : YoungDiagram) (hm : subdiagramCount μ=m) :
    (∏ i : Fin d, (((lowerRowWidths d μ i:ℕ):ℝ)+1))^(d+1) ≤
      (((d+1:ℕ):ℝ)^(d+1)*(m:ℝ))^d := by
  let P : ℝ := ∏ i : Fin d, (((lowerRowWidths d μ i:ℕ):ℝ)+1)
  let a : ℝ := (μ.rowLen 0:ℝ)+1
  have hP0 : 0 ≤ P := by dsimp only [P]; positivity
  have hP : P≤a^d := by
    have he : (∏ _ : Fin d, a) = a^d := by simp
    rw [← he]
    change (∏ i : Fin d, (((lowerRowWidths d μ i:ℕ):ℝ)+1)) ≤ ∏ _ : Fin d, a
    refine Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => ((lowerRowWidths d μ i:ℕ):ℝ)+1) (g := fun _ => a)
      (fun i _ => by positivity) ?_
    intro i _
    dsimp only [lowerRowWidths,a]
    exact_mod_cast Nat.add_le_add_right (μ.rowLen_anti 0 i.succ (Nat.zero_le _)) 1
  have hbound := prod_rowLen_succ_le_scaled_count μ (show 0 < d+1 by omega)
  rw [Fin.prod_univ_succ,hm] at hbound
  simp only [Fin.val_zero] at hbound
  have hb : a*P ≤ (((d+1:ℕ):ℝ)^(d+1)*(m:ℝ)) := by
    have hN : (μ.rowLen 0+1)*(∏ i : Fin d, (μ.rowLen i.succ+1)) ≤ (d+1)^(d+1)*m := hbound
    have hR : (((μ.rowLen 0+1)*(∏ i : Fin d, (μ.rowLen i.succ+1)):ℕ):ℝ) ≤
        (((d+1)^(d+1)*m:ℕ):ℝ) := Nat.cast_le.mpr hN
    simpa only [a,P,lowerRowWidths,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_prod] using hR
  change P^(d+1) ≤ _
  calc
    _ = P*P^d := by rw [pow_succ']
    _ ≤ a^d*P^d := mul_le_mul_of_nonneg_right hP (pow_nonneg hP0 _)
    _ = (a*P)^d := (mul_pow a P d).symm
    _ ≤ _ := pow_le_pow_left₀ (by dsimp [a,P]; positivity) hb _

private theorem periodWeight_bound_of_width_encoding (d : ℕ) (K₀ : ℝ) (hK₀ : 0 ≤ K₀)
    (E : ℕ → Set YoungDiagram) (code : YoungDiagram → Fin d → ℕ)
    (hfinite : ∀ m, (E m).Finite) (hinj : ∀ m, Set.InjOn code (E m))
    (hproduct : ∀ m μ, μ ∈ E m →
      (∏ i : Fin d, ((code μ i : ℝ)+1))^(d+1) ≤ (K₀*(m:ℝ))^d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ((E m).ncard : ℝ)/(m:ℝ) ≤ C * (m:ℝ)^(-(1/((d:ℝ)+1)^2)) := by
  classical
  let D : ℝ := (d:ℝ)+1
  let ε : ℝ := 1/D^2
  let s : ℝ := 1+1/D
  let g (n : ℕ) : ℝ := ((n:ℝ)+1)^(-s)
  let G (e : Fin d → ℕ) : ℝ := ∏ i, g (e i)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hs : 1 < s := by dsimp only [s]; linarith only [one_div_pos.mpr hD]
  have hg₀ (n : ℕ) : 0 ≤ g n := by dsimp only [g]; positivity
  have hg : Summable g := by
    have hh : Summable (fun n : ℕ => (n:ℝ)^(-s)) := Real.summable_nat_rpow.mpr (by linarith)
    simpa only [g,Function.comp_def,Nat.cast_add,Nat.cast_one] using
      hh.comp_injective (show Function.Injective (fun n : ℕ => n+1) from fun n m h => Nat.add_right_cancel h)
  have hG := summable_finite_product_of_nonneg d (fun _ => g) (fun _ => hg₀) (fun _ => hg)
  let K : ℝ := K₀^(1-ε)
  refine ⟨K*(∑' e, G e),mul_nonneg (Real.rpow_nonneg hK₀ _)
    (tsum_nonneg (fun e => Finset.prod_nonneg fun i _ => hg₀ (e i))),?_⟩
  intro m hm
  have hEf := hfinite m
  let F := hEf.toFinset
  let B : ℝ := (K₀*(m:ℝ))^(1-ε)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hterm (μ : YoungDiagram) (hμ : μ ∈ F) : 1 ≤ B*G (code μ) := by
    let X : ℝ := ∏ i : Fin d, (((code μ i:ℕ):ℝ)+1)
    have hX : 0 < X := by dsimp only [X]; positivity
    have hP := hproduct m μ (hEf.mem_toFinset.mp hμ)
    change X^(d+1) ≤ _ at hP
    have h := Real.rpow_le_rpow (pow_nonneg hX.le (d+1)) hP
      (show 0 ≤ s/D by exact div_nonneg (by linarith) hD.le)
    rw [← Real.rpow_natCast_mul hX.le, ← Real.rpow_natCast_mul (by positivity)] at h
    push_cast at h
    have he₁ : ((d:ℝ)+1)*(s/D)=s := by dsimp only [D] at *; field_simp
    have he₂ : (d:ℝ)*(s/D)=1-ε := by
      dsimp only [s,ε,D]
      field_simp
      ring
    rw [he₁,he₂] at h
    have hG' : G (code μ)= (X^s)⁻¹ := by
      rw [← Real.rpow_neg hX.le]
      change (∏ i : Fin d, (((code μ i:ℕ):ℝ)+1)^(-s)) =
        (∏ i : Fin d, (((code μ i:ℕ):ℝ)+1))^(-s)
      exact Real.finsetProd_rpow (Finset.univ : Finset (Fin d))
        (fun i => ((code μ i:ℕ):ℝ)+1) (fun _ _ => by positivity) (-s)
    rw [hG']
    calc
      1 = X^s * (X^s)⁻¹ := (mul_inv_cancel₀ (Real.rpow_pos_of_pos hX _).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hcount : ((E m).ncard:ℝ) ≤ B*(∑' e, G e) := by
    have hf : Set.InjOn (code) (↑F : Set YoungDiagram) := by
      simpa only [F,Set.Finite.coe_toFinset] using hinj m
    calc
      _ = ∑ _ ∈ F, (1:ℝ) := by rw [Set.ncard_eq_toFinset_card (E m) hEf]; simp [F]
      _ ≤ ∑ μ ∈ F, B*G (code μ) := Finset.sum_le_sum hterm
      _ = B*(∑ e ∈ F.image (code), G e) := by
        rw [Finset.mul_sum, Finset.sum_image hf]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hG.sum_le_tsum _ (fun e _ => Finset.prod_nonneg fun i _ => hg₀ (e i))) hB
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ B*(∑' e, G e)/(m:ℝ) := div_le_div_of_nonneg_right hcount hmR.le
    _ = _ := by
      have hB' : B=K*(m:ℝ)^(1-ε) := Real.mul_rpow (by positivity) hmR.le
      change _ = K*(∑' e, G e)*(m:ℝ)^(-ε)
      rw [hB']
      calc
        _ = K*(∑' e, G e)*((m:ℝ)^(1-ε)/(m:ℝ)^(1:ℝ)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by
          rw [← Real.rpow_sub hmR, show 1-ε-1 = -ε by ring]


/-- At every fixed height, the number of tails in a period fiber satisfies
a sublinear power bound. -/
theorem bounded_height_periodWeight_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      (Set.ncard {μ : YoungDiagram | μ.colLen 0 ≤ d+1 ∧ subdiagramCount μ=m} : ℝ)/(m:ℝ)
        ≤ C * (m:ℝ)^(-(1/((d:ℝ)+1)^2)) := by
  apply periodWeight_bound_of_width_encoding d (((d+1:ℕ):ℝ)^(d+1)) (by positivity)
    (fun m => {μ | μ.colLen 0 ≤ d+1 ∧ subdiagramCount μ=m}) (lowerRowWidths d)
    (fun m => (subdiagramCount_fiber_finite m).subset fun _ h => h.2)
    (lowerRowWidths_injOn_period d)
  exact fun m μ hμ => lowerRowProduct_pow_le d m μ hμ.2

end BoundedHeightFibers

section BoundedHeightSmoothObstruction

private theorem summable_prime_support_bounded_height (d : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    Summable (tailFamily_periodWeight {μ | μ.colLen 0 ≤ d+1 ∧ (subdiagramCount μ).primeFactors ⊆ P}) := by
  obtain ⟨C,_,hC⟩ := bounded_height_periodWeight_le d
  apply summable_smooth_restricted_family {μ | μ.colLen 0 ≤ d+1} P hP C
    (-(1/((d:ℝ)+1)^2)) (neg_neg_of_pos (by positivity))
  exact hC

private theorem summable_prime_support_twoRows_over_column (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Summable (tailFamily_periodWeight {μ | μ.rowLen 2 ≤ 1 ∧ (subdiagramCount μ).primeFactors ⊆ P}) :=
  summable_smooth_restricted_family {μ | μ.rowLen 2 ≤ 1} P hP 341 (-1/4) (by norm_num)
    twoRows_over_column_period_weight_le

private theorem tailFamily_periodWeight_union_le (S T : Set YoungDiagram) (m : ℕ) :
    tailFamily_periodWeight (S∪T) m ≤ tailFamily_periodWeight S m + tailFamily_periodWeight T m := by
  have he : {μ | μ ∈ S∪T ∧ subdiagramCount μ=m} =
      {μ | μ ∈ S ∧ subdiagramCount μ=m} ∪ {μ | μ ∈ T ∧ subdiagramCount μ=m} := by
    ext μ
    change (_ ∨ _) ∧ _ ↔ (_ ∧ _) ∨ (_ ∧ _)
    tauto
  unfold tailFamily_periodWeight
  rw [he,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_union_le
    {μ | μ ∈ S ∧ subdiagramCount μ=m} {μ | μ ∈ T ∧ subdiagramCount μ=m}

private theorem tailFamily_periodWeight_transpose (S : Set YoungDiagram) (m : ℕ) :
    tailFamily_periodWeight {μ | μ.transpose ∈ S} m = tailFamily_periodWeight S m := by
  let A := {μ : YoungDiagram | μ.transpose ∈ S ∧ subdiagramCount μ=m}
  let B := {μ : YoungDiagram | μ ∈ S ∧ subdiagramCount μ=m}
  let e : A ≃ B :=
    { toFun := fun μ => ⟨μ.val.transpose, μ.property.1,
        (subdiagramCount_transpose _).trans μ.property.2⟩
      invFun := fun μ => ⟨μ.val.transpose, by simpa only [YoungDiagram.transpose_transpose] using μ.property.1,
        (subdiagramCount_transpose _).trans μ.property.2⟩
      left_inv := fun μ => Subtype.ext (YoungDiagram.transpose_transpose _)
      right_inv := fun μ => Subtype.ext (YoungDiagram.transpose_transpose _) }
  have h := Nat.card_congr e
  simp only [Nat.card_coe_set_eq] at h
  exact congrArg (fun n : ℕ => (n:ℝ)/(m:ℝ)) h

/-- A single profile has only finitely many matching tails at each fixed height or
width bound and each fixed finite set of period primes. The same holds for
two rows over a column and their transposes. The profile may extend any
prescribed residue at one positive modulus. -/
theorem exists_profile_finitely_many_smooth_matches_at_each_height
    (m r : ℕ) (hm : 0 < m) :
    ∃ R : ResidueProfile, R.value m = r%m ∧ ∀ (d : ℕ) (P : Finset ℕ),
      {μ : YoungDiagram | (μ.colLen 0 ≤ d ∨ μ.rowLen 0 ≤ d ∨ μ.rowLen 2 ≤ 1 ∨ μ.colLen 2 ≤ 1) ∧
        (subdiagramCount μ).primeFactors ⊆ P ∧ profileMatches R μ}.Finite := by
  classical
  let P (i : ℕ) : Finset ℕ := (Finset.range (i+1)).filter Nat.Prime
  let A (i : ℕ) : Set YoungDiagram :=
    {μ | μ.colLen 0 ≤ i+1 ∧ (subdiagramCount μ).primeFactors ⊆ P i}
  let B (i : ℕ) : Set YoungDiagram :=
    {μ | μ.rowLen 2 ≤ 1 ∧ (subdiagramCount μ).primeFactors ⊆ P i}
  have hP (i : ℕ) : ∀ p ∈ P i, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let Q (i : ℕ) := A i ∪ B i
  have hQ (i : ℕ) : Summable (tailFamily_periodWeight (Q i)) :=
    (Summable.add (summable_prime_support_bounded_height i (P i) (hP i))
      (summable_prime_support_twoRows_over_column (P i) (hP i))).of_nonneg_of_le
      (tailFamily_periodWeight_nonneg _)
      (tailFamily_periodWeight_union_le _ _)
  let TQ (i : ℕ) : Set YoungDiagram := {μ | μ.transpose ∈ Q i}
  have hT (i : ℕ) : Summable (tailFamily_periodWeight (TQ i)) :=
    (hQ i).congr fun j => (tailFamily_periodWeight_transpose (Q i) j).symm
  have hU (i : ℕ) : Summable (tailFamily_periodWeight (Q i ∪ TQ i)) :=
    (Summable.add (hQ i) (hT i)).of_nonneg_of_le
      (tailFamily_periodWeight_nonneg _)
      (tailFamily_periodWeight_union_le _ _)
  obtain ⟨R,hres,hR⟩ := exists_profile_finitely_many_matches_in_each_summable_family_with_residue
    (fun i => Q i ∪ TQ i) m r hm hU
  refine ⟨R, hres, fun d T => (hR (max d (T.sup id))).subset ?_⟩
  rintro μ ⟨hshape,hprime,hmatch⟩
  let i := max d (T.sup id)
  have hsub : (subdiagramCount μ).primeFactors ⊆ P i := by
    intro p hp
    have hl := (Finset.le_sup (f := id) (hprime hp)).trans (le_max_right d (T.sup id))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),Nat.prime_of_mem_primeFactors hp⟩
  refine ⟨?_,hmatch⟩
  have hle : d ≤ i+1 := (le_max_left d (T.sup id)).trans (Nat.le_succ i)
  have hsub' : (subdiagramCount μ.transpose).primeFactors ⊆ P i := by
    simpa only [subdiagramCount_transpose] using hsub
  rcases hshape with h | h | h | h
  · exact Or.inl (Or.inl ⟨h.trans hle,hsub⟩)
  · exact Or.inr (Or.inl ⟨by simpa only [YoungDiagram.colLen_transpose] using h.trans hle,hsub'⟩)
  · exact Or.inl (Or.inr ⟨h,hsub⟩)
  · exact Or.inr (Or.inr ⟨by simpa only [YoungDiagram.rowLen_transpose] using h,hsub'⟩)

end BoundedHeightSmoothObstruction

section DurfeeEncoding

/-- Encode the arm widths other than the first row of the right arm. -/
private noncomputable def durfeeLowerWidths (d : ℕ) (μ : YoungDiagram) : Fin (d+(d+1)) → ℕ :=
  Fin.addCases (fun i : Fin d => (durfeeArm μ (d+1)).rowLen (i.val+1))
    (fun i : Fin (d+1) => (durfeeArm μ.transpose (d+1)).rowLen i)

private theorem durfeeLowerWidths_left (d : ℕ) (μ : YoungDiagram) (i : Fin d) :
    durfeeLowerWidths d μ (Fin.castAdd (d+1) i) = (durfeeArm μ (d+1)).rowLen (i.val+1) := by
  simp [durfeeLowerWidths]

private theorem durfeeLowerWidths_right (d : ℕ) (μ : YoungDiagram) (i : Fin (d+1)) :
    durfeeLowerWidths d μ (Fin.natAdd d i) = (durfeeArm μ.transpose (d+1)).rowLen i := by
  simp [durfeeLowerWidths]

private theorem durfeeLowerWidths_injOn_period (d m : ℕ) :
    Set.InjOn (durfeeLowerWidths d)
      {μ : YoungDiagram | durfeeRank μ=d+1 ∧ subdiagramCount μ=m} := by
  rintro μ ⟨hμ, hμm⟩ ν ⟨hν, hνm⟩ he
  apply eq_of_dropFirstRow_eq_of_count_eq _ (hμm.trans hνm.symm)
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_dropFirstRow, mem_dropFirstRow]
  let k := d+1
  change durfeeRank μ=k at hμ
  change durfeeRank ν=k at hν
  have corner (ρ : YoungDiagram) (hρ : durfeeRank ρ=k) (hi : i+1<k) (hj : j<k) : (i+1,j) ∈ ρ := by
    have h := (mem_diag_iff_lt_durfeeRank ρ _).mpr (hρ ▸ max_lt hi hj)
    exact ρ.up_left_mem (le_max_left _ _) (le_max_right _ _) h
  have outside (ρ : YoungDiagram) (hρ : durfeeRank ρ=k) (hi : k ≤ i+1) (hj : k ≤ j) : (i+1,j) ∉ ρ := by
    intro h
    have hc := (mem_diag_iff_lt_durfeeRank ρ k).mp (ρ.up_left_mem hi hj h)
    omega
  by_cases hi : i+1 < k <;> by_cases hj : j<k
  · exact iff_of_true (corner μ hμ hi hj) (corner ν hν hi hj)
  · have hed : i<d := by dsimp [k] at hi; omega
    have hmaybe := congrFun he (Fin.castAdd (d+1) (⟨i,hed⟩ : Fin d))
    rw [durfeeLowerWidths_left, durfeeLowerWidths_left] at hmaybe
    have hwidth : (durfeeArm μ k).rowLen (i+1) = (durfeeArm ν k).rowLen (i+1) := hmaybe
    have harm (ρ : YoungDiagram) : (i+1,j-k) ∈ durfeeArm ρ k ↔ (i+1,j) ∈ ρ := by
      rw [mem_durfeeArm, Nat.sub_add_cancel (Nat.le_of_not_gt hj), and_iff_left hi]
    rw [← harm μ, ← harm ν, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hwidth]
  · have hmaybe := congrFun he (Fin.natAdd d (⟨j,hj⟩ : Fin (d+1)))
    rw [durfeeLowerWidths_right, durfeeLowerWidths_right] at hmaybe
    have hwidth : (durfeeArm μ.transpose k).rowLen j = (durfeeArm ν.transpose k).rowLen j := hmaybe
    have harm (ρ : YoungDiagram) : (j,i+1-k) ∈ durfeeArm ρ.transpose k ↔ (i+1,j) ∈ ρ := by
      rw [mem_durfeeArm, Nat.sub_add_cancel (Nat.le_of_not_gt hi), and_iff_left hj,
        YoungDiagram.mem_transpose, Prod.swap_prod_mk]
    rw [← harm μ, ← harm ν, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hwidth]
  · exact iff_of_false (outside μ hμ (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj))
      (outside ν hν (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj))

private theorem durfee_lower_product_pow_le (d m : ℕ) (μ : YoungDiagram)
    (hr : durfeeRank μ=d+1) (hwide : μ.colLen 0 ≤ μ.rowLen 0) (hm : subdiagramCount μ=m) :
    (∏ i : Fin (d+(d+1)), (durfeeLowerWidths d μ i+1))^(d+(d+1)+1) ≤
      (((d+1)^(d+1))^2*m)^(d+(d+1)) := by
  let k := d+1
  let A := durfeeArm μ k
  let T := durfeeArm μ.transpose k
  let a := A.rowLen 0+1
  let P := ∏ i : Fin (d+k), (durfeeLowerWidths d μ i+1)
  have hp_split : P=(∏ i : Fin d, (A.rowLen (i.val+1)+1)) * ∏ i : Fin k, (T.rowLen i+1) := by
    dsimp only [P]
    rw [Fin.prod_univ_add]
    simp only [durfeeLowerWidths_left,durfeeLowerWidths_right,A,T,k]
  have hrT : durfeeRank μ.transpose=k := (durfeeRank_transpose μ).trans hr
  have hT : T.rowLen 0 ≤ A.rowLen 0 := by
    have hA := rowLen_zero_eq_durfeeArm_add_rank (ν := μ) hr
    have hB := rowLen_zero_eq_durfeeArm_add_rank (ν := μ.transpose) hrT
    simp only [YoungDiagram.rowLen_transpose] at hB
    change μ.rowLen 0=k+A.rowLen 0 at hA
    change μ.colLen 0=k+T.rowLen 0 at hB
    omega
  have hP : P≤a^(d+k) := by
    rw [← show (∏ _ : Fin (d+k), a)=a^(d+k) by simp]
    refine Finset.prod_le_prod' (fun i _ => ?_)
    refine Fin.addCases (motive := fun i => durfeeLowerWidths d μ i + 1 ≤ a) ?_ ?_ i
    · intro j
      rw [durfeeLowerWidths_left]
      exact Nat.add_le_add_right (A.rowLen_anti 0 (j.val+1) (Nat.zero_le _)) 1
    · intro j
      rw [durfeeLowerWidths_right]
      exact Nat.add_le_add_right ((T.rowLen_anti 0 j (Nat.zero_le _)).trans hT) 1
  have hprod : subdiagramCount A * subdiagramCount T ≤ m := by
    have h := Finset.single_le_sum (f := fun j => subdiagramCount (durfeeArm μ j) *
      subdiagramCount (durfeeArm μ.transpose j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show k < durfeeRank μ+1 by omega))
    rw [← subdiagramCount_eq_sum_durfee, hm] at h
    exact h
  have hA := prod_rowLen_succ_le_scaled_count A (show 0<k by omega)
  have hT' := prod_rowLen_succ_le_scaled_count T (show 0<k by omega)
  have hmul : a*P ≤ (k^k)^2*m := by
    have h := Nat.mul_le_mul hA hT'
    change ((∏ i : Fin (d+1), (A.rowLen i+1)) * (∏ i : Fin k, (T.rowLen i+1))) ≤ _ at h
    rw [Fin.prod_univ_succ] at h
    simp only [Fin.val_zero, Fin.val_succ] at h
    rw [mul_assoc, ← hp_split] at h
    change a*P ≤ _ at h
    calc
      _ ≤ (k^k*subdiagramCount A)*(k^k*subdiagramCount T) := h
      _ = (k^k)^2*(subdiagramCount A*subdiagramCount T) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hprod
  change P^(d+k+1) ≤ _
  calc
    _ = P*P^(d+k) := by rw [pow_succ']
    _ ≤ a^(d+k)*P^(d+k) := Nat.mul_le_mul_right _ hP
    _ = (a*P)^(d+k) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hmul _

end DurfeeEncoding

section DurfeeSmoothObstruction

/-- At every fixed positive Durfee rank, the width-oriented period fibers
satisfy a sublinear power bound. -/
theorem durfeeRank_wide_periodWeight_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      (Set.ncard {μ : YoungDiagram | durfeeRank μ=d+1 ∧ μ.colLen 0 ≤ μ.rowLen 0 ∧
        subdiagramCount μ=m} : ℝ)/(m:ℝ)
        ≤ C * (m:ℝ)^(-(1/(((d+(d+1):ℕ):ℝ)+1)^2)) := by
  apply periodWeight_bound_of_width_encoding (d+(d+1)) ((((d+1)^(d+1))^2 : ℕ):ℝ)
    (by positivity)
    (fun m => {μ | durfeeRank μ=d+1 ∧ μ.colLen 0 ≤ μ.rowLen 0 ∧ subdiagramCount μ=m})
    (durfeeLowerWidths d)
  · intro m
    exact (subdiagramCount_fiber_finite m).subset fun _ h => h.2.2
  · intro m
    apply (durfeeLowerWidths_injOn_period d m).mono
    intro μ hμ
    exact ⟨hμ.1,hμ.2.2⟩
  · intro m μ hμ
    exact_mod_cast durfee_lower_product_pow_le d m μ hμ.1 hμ.2.1 hμ.2.2

private theorem summable_smooth_durfee_rank (d : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Summable (tailFamily_periodWeight
      {μ | durfeeRank μ=d+1 ∧ (subdiagramCount μ).primeFactors ⊆ P}) := by
  let W : Set YoungDiagram := {μ | durfeeRank μ=d+1 ∧ μ.colLen 0 ≤ μ.rowLen 0}
  let A : Set YoungDiagram := {μ | μ ∈ W ∧ (subdiagramCount μ).primeFactors ⊆ P}
  let B : Set YoungDiagram := {μ | μ.transpose ∈ A}
  obtain ⟨C,_,hC⟩ := durfeeRank_wide_periodWeight_le d
  have hA : Summable (tailFamily_periodWeight A) := by
    apply summable_smooth_restricted_family W P hP C
      (-(1/(((d+(d+1):ℕ):ℝ)+1)^2)) (neg_neg_of_pos (by positivity))
    intro m hm
    simpa only [tailFamily_periodWeight, W, Set.mem_ofPred_eq, and_assoc] using hC m hm
  have hB : Summable (tailFamily_periodWeight B) := by
    have hs : tailFamily_periodWeight B = tailFamily_periodWeight A :=
      funext (tailFamily_periodWeight_transpose A)
    rwa [hs]
  have he : {μ | durfeeRank μ=d+1 ∧ (subdiagramCount μ).primeFactors ⊆ P}=A∪B := by
    ext μ
    change (durfeeRank μ=d+1 ∧ (subdiagramCount μ).primeFactors ⊆ P) ↔
      (durfeeRank μ=d+1 ∧ μ.colLen 0 ≤ μ.rowLen 0) ∧ (subdiagramCount μ).primeFactors ⊆ P ∨
        (durfeeRank μ.transpose=d+1 ∧ μ.transpose.colLen 0 ≤ μ.transpose.rowLen 0) ∧
        (subdiagramCount μ.transpose).primeFactors ⊆ P
    simp only [durfeeRank_transpose, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose,
      subdiagramCount_transpose]
    rcases le_total (μ.colLen 0) (μ.rowLen 0) with h | h <;> tauto
  rw [he]
  exact (hA.add hB).of_nonneg_of_le (tailFamily_periodWeight_nonneg _)
    (tailFamily_periodWeight_union_le A B)

private theorem summable_smooth_durfee_bounded (d : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Summable (tailFamily_periodWeight
      {μ | 0 < durfeeRank μ ∧ durfeeRank μ ≤ d ∧ (subdiagramCount μ).primeFactors ⊆ P}) := by
  induction d with
  | zero =>
    have he : {μ | 0 < durfeeRank μ ∧ durfeeRank μ ≤ 0 ∧ (subdiagramCount μ).primeFactors ⊆ P} = ∅ := by
      ext μ
      change (0 < durfeeRank μ ∧ durfeeRank μ ≤ 0 ∧ (subdiagramCount μ).primeFactors ⊆ P) ↔ False
      exact ⟨fun h => (Nat.not_lt_of_ge h.2.1) h.1, False.elim⟩
    rw [he]
    have hz : tailFamily_periodWeight (∅ : Set YoungDiagram) = 0 := by
      funext m
      simp [tailFamily_periodWeight]
    rw [hz]
    exact summable_zero
  | succ d ih =>
    let A : Set YoungDiagram :=
      {μ | 0 < durfeeRank μ ∧ durfeeRank μ ≤ d ∧ (subdiagramCount μ).primeFactors ⊆ P}
    let B : Set YoungDiagram := {μ | durfeeRank μ=d+1 ∧ (subdiagramCount μ).primeFactors ⊆ P}
    have he : {μ | 0 < durfeeRank μ ∧ durfeeRank μ ≤ d+1 ∧ (subdiagramCount μ).primeFactors ⊆ P}=A∪B := by
      ext μ
      change (0 < durfeeRank μ ∧ durfeeRank μ ≤ d+1 ∧ (subdiagramCount μ).primeFactors ⊆ P) ↔
        (0 < durfeeRank μ ∧ durfeeRank μ ≤ d ∧ (subdiagramCount μ).primeFactors ⊆ P) ∨
          (durfeeRank μ=d+1 ∧ (subdiagramCount μ).primeFactors ⊆ P)
      constructor
      · rintro ⟨hp,hle,hp'⟩
        by_cases h : durfeeRank μ ≤ d
        · exact Or.inl ⟨hp,h,hp'⟩
        · exact Or.inr ⟨by omega,hp'⟩
      · rintro (⟨hp,hle,hp'⟩ | ⟨hr,hp'⟩)
        · exact ⟨hp,hle.trans (Nat.le_succ _),hp'⟩
        · exact ⟨by omega,hr.le,hp'⟩
    rw [he]
    exact (ih.add (summable_smooth_durfee_rank d P hP)).of_nonneg_of_le
      (tailFamily_periodWeight_nonneg _) (tailFamily_periodWeight_union_le A B)

private theorem eq_bot_of_durfeeRank_zero {μ : YoungDiagram} (hμ : durfeeRank μ=0) : μ=⊥ := by
  apply le_antisymm _ bot_le
  rintro ⟨i,j⟩ h
  have hc := (mem_diag_iff_lt_durfeeRank μ 0).mp (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) h)
  omega

/-- A compatible profile can realize a prescribed residue and have only
finitely many complete matches at each fixed Durfee rank bound and each fixed
finite set of period primes. -/
theorem exists_profile_finitely_many_smooth_matches_at_bounded_durfee_rank
    (m r : ℕ) (hm : 0 < m) :
    ∃ R : ResidueProfile, R.value m = r%m ∧ ∀ (d : ℕ) (T : Finset ℕ),
      {μ : YoungDiagram | durfeeRank μ ≤ d ∧ (subdiagramCount μ).primeFactors ⊆ T ∧
        profileMatches R μ}.Finite := by
  classical
  let P (i : ℕ) : Finset ℕ := (Finset.range (i+1)).filter Nat.Prime
  let Q (i : ℕ) : Set YoungDiagram :=
    {μ | 0 < durfeeRank μ ∧ durfeeRank μ ≤ i ∧ (subdiagramCount μ).primeFactors ⊆ P i}
  have hQ (i : ℕ) : Summable (tailFamily_periodWeight (Q i)) :=
    summable_smooth_durfee_bounded i (P i) (fun p hp => (Finset.mem_filter.mp hp).2)
  obtain ⟨R, hres, hR⟩ := exists_profile_finitely_many_matches_in_each_summable_family_with_residue Q m r hm hQ
  refine ⟨R, hres, fun d T => ?_⟩
  refine ((hR (max d (T.sup id))).union (Set.finite_singleton ⊥)).subset ?_
  rintro μ ⟨hrank,hprime,hmatch⟩
  by_cases hp : 0 < durfeeRank μ
  · let i := max d (T.sup id)
    apply Or.inl
    refine ⟨⟨hp,hrank.trans (le_max_left _ _),?_⟩,hmatch⟩
    intro p hmem
    have hl := (Finset.le_sup (f := id) (hprime hmem)).trans (le_max_right d (T.sup id))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),Nat.prime_of_mem_primeFactors hmem⟩
  · exact Or.inr (eq_bot_of_durfeeRank_zero (by omega))

end DurfeeSmoothObstruction

section ArmFactorTransfer

private theorem length_lt_prod_of_one_lt (l : List ℕ) (h : ∀ p ∈ l, 1 < p) :
    l.length < l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (List.mem_cons_self)
    have hh := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hmul : 2*l.prod ≤ p*l.prod := Nat.mul_le_mul_right _ hp
    simp only [List.length_cons, List.prod_cons]
    omega

private theorem two_pow_length_le_prod (l : List ℕ) (h : ∀ p ∈ l, 1 < p) :
    2^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h p List.mem_cons_self)
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem coprime_prod_of_list (l : List ℕ) (w : ℕ) (h : ∀ p ∈ l, p.Coprime w) :
    l.prod.Coprime w := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_left]
    exact ⟨h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

private theorem exists_many_unit_divisors_with_large_quotient (Y w v k reserve : ℕ)
    (hY : 0 < Y) (hw : 0 < w) (hv : v ≤ 2^reserve)
    (h : w.totient*k + reserve ≤ (Y.primeFactorsList.filter (fun p => decide (p.Coprime w))).length) :
    ∃ D : Finset ℕ, k < D.card ∧
      ∀ d ∈ D, 0 < d ∧ d ∣ Y ∧ d ≡ 1 [MOD w] ∧ v ≤ Y/d := by
  classical
  let f := Y.primeFactorsList.filter (fun p => decide (p.Coprime w))
  change w.totient*k + reserve ≤ f.length at h
  let T := Finset.range (f.length-reserve+1)
  let P (i : ℕ) := (f.take i).prod
  have hf (p : ℕ) (hp : p ∈ f) : 1 < p ∧ p.Coprime w := by
    have hp' := List.mem_filter.mp hp
    exact ⟨(Nat.prime_of_mem_primeFactorsList hp'.1).one_lt, of_decide_eq_true hp'.2⟩
  have hpos (i : ℕ) : 0 < P i :=
    (Nat.zero_le _).trans_lt (length_lt_prod_of_one_lt _ (fun p hp => (hf p (List.mem_of_mem_take hp)).1))
  have hcop (i : ℕ) : (P i).Coprime w :=
    coprime_prod_of_list _ w (fun p hp => (hf p (List.mem_of_mem_take hp)).2)
  have hdP {i j : ℕ} (hij : i ≤ j) : P i ∣ P j :=
    (List.take_sublist_take_left hij).prod_dvd_prod
  have hsdiv : f.prod ∣ Y := by
    have hdiv := (List.filter_sublist (l := Y.primeFactorsList)
      (p := fun p => decide (p.Coprime w))).prod_dvd_prod
    simpa only [f, Nat.prod_primeFactorsList hY.ne'] using hdiv
  have hdY (i : ℕ) : P i ∣ Y := by
    apply Dvd.dvd.trans _ hsdiv
    exact ⟨(f.drop i).prod, (List.prod_take_mul_prod_drop _ _).symm⟩
  have hbound (i : ℕ) (hi : i ∈ T) : v ≤ Y / P i := by
    have hi' : i < f.length - reserve + 1 := Finset.mem_range.mp hi
    have hvlen : reserve ≤ (f.drop i).length := by rw [List.length_drop]; omega
    have hdrop := two_pow_length_le_prod (f.drop i) (fun p hp => (hf p (List.mem_of_mem_drop hp)).1)
    have hvprod := hv.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hvlen).trans hdrop)
    have hmul : P i * (f.drop i).prod = f.prod := List.prod_take_mul_prod_drop _ _
    have hle : P i * (f.drop i).prod ≤ Y := hmul.trans_le (Nat.le_of_dvd hY hsdiv)
    exact hvprod.trans ((Nat.le_div_iff_mul_le (hpos i)).mpr (by simpa only [mul_comm] using hle))
  have hstrict : StrictMonoOn P (T : Set ℕ) := by
    intro i hi j hj hij
    have hj' : j < f.length-reserve+1 := Finset.mem_range.mp hj
    have hi' : i < f.length := by omega
    have he : P (i+1) = P i * f[i] := List.prod_take_succ f i hi'
    have hp := (hf f[i] (List.getElem_mem hi')).1
    calc
      P i < P (i+1) := by rw [he]; simpa only [mul_one] using (mul_lt_mul_of_pos_left hp (hpos i))
      _ ≤ P j := Nat.le_of_dvd (hpos j) (hdP (Nat.succ_le_of_lt hij))
  obtain ⟨r, _, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := T) (t := (Finset.range w).filter (fun x => w.Coprime x))
    (f := fun i => P i % w) (n := k)
    (fun i _ => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hw), ?_⟩
      unfold Nat.Coprime
      rw [Nat.gcd_comm w (P i % w), ← Nat.gcd_rec]
      exact (hcop i).symm) (by
      rw [← Nat.totient_eq_card_coprime, Finset.card_range]
      omega)
  let F := T.filter (fun i => P i % w = r)
  have hF : k < F.card := hr
  have hne : F.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hF)
  let b := F.min' hne
  have hb : b ∈ F := F.min'_mem _
  let d (i : ℕ) := P i / P b
  have hmul (i : ℕ) (hi : i ∈ F) : P b * d i = P i := by
    exact Nat.mul_div_cancel' (hdP (F.min'_le _ hi))
  have hinj : Set.InjOn d (F : Set ℕ) := by
    intro i hi j hj he
    have hp : P i = P j := (hmul i hi).symm.trans ((congrArg (P b * ·) he).trans (hmul j hj))
    exact hstrict.injOn (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hp
  refine ⟨F.image d, ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn hinj]
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hp : 0 < d i := Nat.pos_of_ne_zero (fun h0 => by
      have he := hmul i hi
      rw [h0, mul_zero] at he
      exact (hpos i).ne' he.symm)
    have hdz : d i ∣ Y := (show d i ∣ P i by rw [← hmul i hi]; exact dvd_mul_left _ _).trans (hdY i)
    have hmod : d i ≡ 1 [MOD w] := by
      apply Nat.ModEq.cancel_left_of_coprime (hcop b).symm
      rw [hmul i hi, mul_one]
      exact ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hb).2).symm
    refine ⟨hp, hdz, hmod, (hbound i (Finset.mem_filter.mp hi).1).trans ?_⟩
    have hdle : d i ≤ P i := by rw [← hmul i hi]; exact Nat.le_mul_of_pos_left _ (hpos b)
    exact Nat.div_le_div_left hdle hp

private theorem colLen_extendRow_zero_of_pos (μ : YoungDiagram) (a : ℕ) (hμ : 0 < μ.colLen 0) :
    (extendRow μ a).colLen 0 = μ.colLen 0 := by
  apply eq_of_lt_iff_lt
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_extendRow, YoungDiagram.mem_iff_lt_colLen]
  constructor
  · rintro (h | ⟨rfl, _⟩)
    · exact h
    · exact hμ
  · exact Or.inl

private theorem extendCol_zero_eq (μ : YoungDiagram) : extendCol μ 0 = μ := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_extendCol]
  exact ⟨fun h => h.elim id (fun ⟨he, hi⟩ => by
    subst j
    exact YoungDiagram.mem_iff_lt_colLen.mpr (by simpa using hi)), Or.inl⟩

private theorem dropFirstCol_dropFirstRow_extend_arms (μ : YoungDiagram)
    (hμ : 0 < μ.colLen 0) (a b : ℕ) :
    dropFirstCol (dropFirstRow (extendRow (extendCol μ b) a)) =
      dropFirstCol (dropFirstRow μ) := by
  rw [show ∀ ν, dropFirstRow (extendRow ν a) = dropFirstRow ν from fun ν =>
    dropFirstRow_prependRow _ _, dropFirstRow_extendCol hμ]
  simp only [dropFirstCol, extendCol, YoungDiagram.transpose_transpose]
  rw [show ∀ ν, dropFirstRow (extendRow ν b) = dropFirstRow ν from fun ν =>
    dropFirstRow_prependRow _ _]

private theorem arm_extension_inner_fiber_ge_of_transfer_divisors (μ : YoungDiagram)
    (hμ : 0 < μ.colLen 0) (a b : ℕ) (D : Finset ℕ)
    (hdiv :
      let u := subdiagramCount (dropFirstRow μ)
      let v := subdiagramCount (dropFirstCol μ)
      let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
      let x := u + w*b
      let y := v + w*a
      ∀ d ∈ D, 0 < d ∧ d ∣ y ∧ x*d ≡ x [MOD w] ∧ y ≡ y/d [MOD w] ∧ v ≤ y/d) :
    D.card ≤ Set.ncard {ν : YoungDiagram |
      subdiagramCount ν = subdiagramCount (extendRow (extendCol μ b) a) ∧
      dropFirstCol (dropFirstRow ν) = dropFirstCol (dropFirstRow μ)} := by
  classical
  let u := subdiagramCount (dropFirstRow μ)
  let v := subdiagramCount (dropFirstCol μ)
  let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
  let x := u + w*b
  let y := v + w*a
  let n := subdiagramCount (extendRow (extendCol μ b) a)
  have hu : 0 < u := count_pos _
  have hw : 0 < w := count_pos _
  have hx : 0 < x := by dsimp [x]; omega
  have hold : w*n + u*v = w*subdiagramCount μ + x*y := by
    dsimp only [n]
    rw [subdiagramCount_extend_arms μ hμ]
    change w*(subdiagramCount μ + a*u + b*v + a*b*w) + u*v = _
    dsimp only [x,y]
    ring
  have hex (d : ℕ) (hd : d ∈ D) : ∃ a' b', subdiagramCount (extendRow (extendCol μ b') a') = n ∧
      u + w*b' = x*d := by
    obtain ⟨hdpos, hdvd, hxm, hym, hdbound⟩ := hdiv d hd
    change v ≤ y/d at hdbound
    have hxd : u ≤ x*d := by
      exact (Nat.le_add_right u (w*b)).trans (Nat.le_mul_of_pos_right _ hdpos)
    have hxmod : u ≡ x*d [MOD w] := by
      have he : x ≡ u [MOD w] := by
        change u + w*b ≡ u [MOD w]
        rw [add_comm]
        exact Nat.ModEq.modulus_mul_add
      exact (hxm.trans he).symm
    have hymod : v ≡ y/d [MOD w] := by
      have he : y ≡ v [MOD w] := by
        change v + w*a ≡ v [MOD w]
        rw [add_comm]
        exact Nat.ModEq.modulus_mul_add
      exact he.symm.trans hym
    obtain ⟨b', hb'⟩ := (Nat.modEq_iff_dvd' hxd).mp hxmod
    obtain ⟨a', ha'⟩ := (Nat.modEq_iff_dvd' hdbound).mp hymod
    have hbmap : u + w*b' = x*d := by omega
    have hamap : v + w*a' = y/d := by omega
    have hnew : w*subdiagramCount (extendRow (extendCol μ b') a') + u*v =
        w*subdiagramCount μ + (u + w*b')*(v + w*a') := by
      rw [subdiagramCount_extend_arms μ hμ]
      change w*(subdiagramCount μ + a'*u + b'*v + a'*b'*w) + u*v = _
      ring
    rw [hbmap, hamap, mul_assoc, Nat.mul_div_cancel' hdvd] at hnew
    exact ⟨a', b', Nat.eq_of_mul_eq_mul_left hw (Nat.add_right_cancel (hnew.trans hold.symm)), hbmap⟩
  choose a' b' hn' hb' using hex
  let T : Set YoungDiagram := {ν | subdiagramCount ν = n ∧
    dropFirstCol (dropFirstRow ν) = dropFirstCol (dropFirstRow μ)}
  let : Finite T := ((subdiagramCount_fiber_finite n).subset fun _ h => h.1).to_subtype
  let f (d : (D : Set ℕ)) : T := ⟨extendRow (extendCol μ (b' d.val d.property)) (a' d.val d.property),
    hn' d.val d.property, dropFirstCol_dropFirstRow_extend_arms μ hμ _ _⟩
  have hheight (d : (D : Set ℕ)) : (f d).val.colLen 0 = μ.colLen 0+b' d.val d.property := by
    change (extendRow (extendCol μ (b' d.val d.property)) (a' d.val d.property)).colLen 0 = _
    rw [colLen_extendRow_zero_of_pos, colLen_extendCol_zero]
    rw [colLen_extendCol_zero]
    exact Nat.add_pos_left hμ _
  have hinj : Function.Injective f := by
    intro d e he
    have hh := congrArg (fun m : T => m.val.colLen 0) he
    rw [hheight d, hheight e] at hh
    have hbb := Nat.add_left_cancel hh
    have hd := hb' d.val d.property
    have hed := hb' e.val e.property
    rw [hbb, hed] at hd
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hx hd.symm)
  have hcard := Nat.card_le_card_of_injective f hinj
  simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard
  exact hcard

/-- A common divisor of the two initial arm values and the interior count can be
removed before counting prime factors coprime to the remaining modulus. -/
theorem arm_extension_inner_fiber_ge_of_normalized_factors (μ : YoungDiagram)
    (hμ : 0 < μ.colLen 0) (a b k reserve g : ℕ) :
    let u := subdiagramCount (dropFirstRow μ)
    let v := subdiagramCount (dropFirstCol μ)
    let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
    let y := v + w*a
    g ∣ u → g ∣ v → g ∣ w → v/g ≤ 2^reserve →
    (w/g).totient*k+reserve ≤
      ((y/g).primeFactorsList.filter (fun p => decide (p.Coprime (w/g)))).length →
    k+1 ≤ Set.ncard {ν : YoungDiagram |
      subdiagramCount ν = subdiagramCount (extendRow (extendCol μ b) a) ∧
      dropFirstCol (dropFirstRow ν) = dropFirstCol (dropFirstRow μ)} := by
  intro u v w y hgu hgv hgw hreserve h
  let x := u + w*b
  have hx : g ∣ x := Nat.dvd_add hgu (hgw.trans (dvd_mul_right w b))
  have hy : g ∣ y := Nat.dvd_add hgv (hgw.trans (dvd_mul_right w a))
  have hmul_x : g*(x/g) = x := Nat.mul_div_cancel' hx
  have hmul_y : g*(y/g) = y := Nat.mul_div_cancel' hy
  have hmul_w : g*(w/g) = w := Nat.mul_div_cancel' hgw
  have hmul_v : g*(v/g) = v := Nat.mul_div_cancel' hgv
  have hw : 0 < w/g := Nat.pos_of_ne_zero (fun hz => by
    rw [hz, mul_zero] at hmul_w
    exact (count_pos (dropFirstCol (dropFirstRow μ))).ne' hmul_w.symm)
  have hypos : 0 < y := (count_pos (dropFirstCol μ)).trans_le (Nat.le_add_right _ _)
  have hY : 0 < y/g := Nat.pos_of_ne_zero (fun hz => by
    rw [hz, mul_zero] at hmul_y
    exact hypos.ne' hmul_y.symm)
  obtain ⟨D, hD, hdiv⟩ := exists_many_unit_divisors_with_large_quotient
    (y/g) (w/g) (v/g) k reserve hY hw hreserve h
  refine (Nat.succ_le_of_lt hD).trans
    (arm_extension_inner_fiber_ge_of_transfer_divisors μ hμ a b D ?_)
  change ∀ d ∈ D, 0 < d ∧ d ∣ y ∧ x*d ≡ x [MOD w] ∧ y ≡ y/d [MOD w] ∧ v ≤ y/d
  intro d hd
  obtain ⟨hdpos, hdy, hdm, hdge⟩ := hdiv d hd
  have hdy' : d ∣ y := by
    calc
      d ∣ y/g := hdy
      _ ∣ g*(y/g) := dvd_mul_left _ _
      _ = y := hmul_y
  have hxmod := ((hdm.mul_left (x/g)).mul_left' g)
  rw [mul_one, ← mul_assoc, hmul_x, hmul_w] at hxmod
  have hdiv_eq : y/d = g*(y/g/d) := by
    calc
      y/d = (g*(y/g))/d := congrArg (· / d) hmul_y.symm
      _ = _ := Nat.mul_div_assoc g hdy
  have hymod := ((hdm.mul_right (y/g/d)).mul_left' g)
  rw [one_mul, Nat.mul_div_cancel' hdy, hmul_y, hmul_w, ← hdiv_eq] at hymod
  exact ⟨hdpos, hdy', hxmod, hymod,
    hmul_v.symm.trans_le ((Nat.mul_le_mul_left g hdge).trans_eq hdiv_eq.symm)⟩

/-- Transfer coprime factors between the two arms of a known diagram. Many prime
factors in one arm value force many distinct diagrams with the same count and
the same interior after deleting the first row and column. -/
theorem arm_extension_inner_fiber_ge_of_coprime_factors (μ : YoungDiagram) (hμ : 0 < μ.colLen 0)
    (a b k reserve : ℕ) :
    let v := subdiagramCount (dropFirstCol μ)
    let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
    let y := v + w*a
    v ≤ 2^reserve →
    w.totient*k+reserve ≤ (y.primeFactorsList.filter (fun p => decide (p.Coprime w))).length →
    k+1 ≤ Set.ncard {ν : YoungDiagram |
      subdiagramCount ν = subdiagramCount (extendRow (extendCol μ b) a) ∧
      dropFirstCol (dropFirstRow ν) = dropFirstCol (dropFirstRow μ)} := by
  simpa only [Nat.div_one] using
    (show _ → _ → _ from
      arm_extension_inner_fiber_ge_of_normalized_factors μ hμ a b k reserve 1
        (one_dvd _) (one_dvd _) (one_dvd _))

theorem arm_extension_fiber_ge_of_coprime_factors (μ : YoungDiagram) (hμ : 0 < μ.colLen 0)
    (a b k reserve : ℕ) :
    let v := subdiagramCount (dropFirstCol μ)
    let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
    let y := v + w*a
    v ≤ 2^reserve →
    w.totient*k+reserve ≤ (y.primeFactorsList.filter (fun p => decide (p.Coprime w))).length →
    k+1 ≤ Set.ncard {ν : YoungDiagram |
      subdiagramCount ν = subdiagramCount (extendRow (extendCol μ b) a)} := by
  intro v w y hreserve h
  refine (arm_extension_inner_fiber_ge_of_coprime_factors μ hμ a b k reserve hreserve h).trans ?_
  exact Set.ncard_le_ncard (fun _ hν => hν.1) (subdiagramCount_fiber_finite _)

private theorem matched_tail_arm_extension (τ : YoungDiagram) (n : ℕ)
    (hbase : tailBase τ ≤ n) (hmatch : tailMatches τ n) :
    let μ := prependRow (tailWidth τ) τ (tailWidth_le τ)
    let a := (n-tailBase τ)/subdiagramCount τ
    0 < μ.colLen 0 ∧ dropFirstRow μ = τ ∧ subdiagramCount (extendRow (extendCol μ 0) a) = n := by
  intro μ a
  have hwidth : 0 < tailWidth τ := (Nat.zero_lt_succ (τ.colLen 0 + 1)).trans_le (le_max_right _ _)
  have hμ : 0 < μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (mem_prependRow_zero.mpr hwidth)
  have hτ : dropFirstRow μ = τ := dropFirstRow_prependRow τ (tailWidth_le τ)
  refine ⟨hμ, hτ, ?_⟩
  rw [extendCol_zero_eq, subdiagramCount_extendRow, hτ]
  change tailBase τ + a * subdiagramCount τ = n
  have hd := (Nat.modEq_iff_dvd' hbase).mp hmatch
  dsimp only [a]
  rw [Nat.div_mul_cancel hd, Nat.add_sub_of_le hbase]

/-- Every matching tail gives an arithmetic test for a small counting fiber.
The factors in the test are counted with multiplicity. -/
theorem coprime_arm_factors_lt_of_small_fiber (τ : YoungDiagram) (n k reserve : ℕ)
    (hbase : tailBase τ ≤ n) (hmatch : tailMatches τ n)
    (hsmall : Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} ≤ k) :
    let μ := prependRow (tailWidth τ) τ (tailWidth_le τ)
    let v := subdiagramCount (dropFirstCol μ)
    let w := subdiagramCount (dropFirstCol τ)
    let y := v + w*((n-tailBase τ)/subdiagramCount τ)
    v ≤ 2^reserve →
    (y.primeFactorsList.filter (fun p => decide (p.Coprime w))).length < w.totient*k+reserve := by
  intro μ v w y hreserve
  let a := (n-tailBase τ)/subdiagramCount τ
  have ⟨hμ, hτ, hcount⟩ : 0 < μ.colLen 0 ∧ dropFirstRow μ = τ ∧
      subdiagramCount (extendRow (extendCol μ 0) a) = n :=
    matched_tail_arm_extension τ n hbase hmatch
  by_contra! hlarge
  have hbound := arm_extension_fiber_ge_of_coprime_factors μ hμ a 0 k reserve hreserve (by
    let P (m : ℕ) := m.totient*k+reserve ≤
      ((v+m*a).primeFactorsList.filter (fun p => decide (p.Coprime m))).length
    change P (subdiagramCount (dropFirstCol (dropFirstRow μ)))
    rw [hτ]
    exact hlarge)
  rw [hcount] at hbound
  exact (Nat.not_succ_le_self k) (hbound.trans hsmall)

/-- Arm transfers from matched tails with distinct interiors add to the same
counting fiber, since their output diagrams have distinct interiors. -/
theorem sum_arm_factor_bounds_of_distinct_interiors (T : Finset YoungDiagram) (n : ℕ)
    (gain reserve : YoungDiagram → ℕ)
    (hinj : Set.InjOn dropFirstCol (T : Set YoungDiagram))
    (hseed : ∀ τ ∈ T, tailBase τ ≤ n ∧ tailMatches τ n)
    (hfactors : ∀ τ ∈ T,
      let μ := prependRow (tailWidth τ) τ (tailWidth_le τ)
      let v := subdiagramCount (dropFirstCol μ)
      let w := subdiagramCount (dropFirstCol τ)
      let y := v + w*((n-tailBase τ)/subdiagramCount τ)
      v ≤ 2^(reserve τ) ∧ w.totient * gain τ + reserve τ ≤
        (y.primeFactorsList.filter (fun p => decide (p.Coprime w))).length) :
    ∑ τ ∈ T, (gain τ + 1) ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} := by
  classical
  let S : Set YoungDiagram := {ν | subdiagramCount ν = n}
  let F := (subdiagramCount_fiber_finite n).toFinset
  let B (τ : YoungDiagram) := F.filter (fun ν => dropFirstCol (dropFirstRow ν) = dropFirstCol τ)
  have hB (τ : YoungDiagram) : (B τ : Set YoungDiagram) =
      {ν | subdiagramCount ν = n ∧ dropFirstCol (dropFirstRow ν) = dropFirstCol τ} := by
    ext ν
    simp [B, F]
  have hcard (τ : YoungDiagram) (hτT : τ ∈ T) : gain τ + 1 ≤ (B τ).card := by
    obtain ⟨hbase, hmatch⟩ := hseed τ hτT
    let μ := prependRow (tailWidth τ) τ (tailWidth_le τ)
    let a := (n-tailBase τ)/subdiagramCount τ
    have ⟨hμ, hτ, hcount⟩ : 0 < μ.colLen 0 ∧ dropFirstRow μ = τ ∧
        subdiagramCount (extendRow (extendCol μ 0) a) = n :=
      matched_tail_arm_extension τ n hbase hmatch
    have hf := hfactors τ hτT
    have h := arm_extension_inner_fiber_ge_of_coprime_factors μ hμ a 0 (gain τ) (reserve τ)
      hf.1 (by
        let v := subdiagramCount (dropFirstCol μ)
        let P (m : ℕ) := m.totient * gain τ + reserve τ ≤
          ((v+m*a).primeFactorsList.filter (fun p => decide (p.Coprime m))).length
        change P (subdiagramCount (dropFirstCol (dropFirstRow μ)))
        rw [hτ]
        exact hf.2)
    rw [hcount, hτ, ← hB, Set.ncard_coe_finset] at h
    exact h
  have hdis : (T : Set YoungDiagram).PairwiseDisjoint B := by
    intro τ hτ σ hσ hne
    apply Finset.disjoint_left.mpr
    intro ν hντ hνσ
    exact hne (hinj hτ hσ ((Finset.mem_filter.mp hντ).2.symm.trans (Finset.mem_filter.mp hνσ).2))
  calc
    ∑ τ ∈ T, (gain τ + 1) ≤ ∑ τ ∈ T, (B τ).card := Finset.sum_le_sum hcard
    _ = (T.biUnion B).card := (Finset.card_biUnion hdis).symm
    _ ≤ F.card := Finset.card_le_card fun ν hν => by
      obtain ⟨τ, _, hντ⟩ := Finset.mem_biUnion.mp hν
      exact (Finset.mem_filter.mp hντ).1
    _ = S.ncard := (Set.ncard_eq_toFinset_card S (subdiagramCount_fiber_finite n)).symm

end ArmFactorTransfer

section ArmAgreementGrowth

private theorem exists_agreement_modulus_with_many_factors (R : ResidueProfile) (d s K : ℕ) (z : ℤ)
    (h : ∀ B : ℕ, ∃ q : ℕ, B < q ∧ q.Coprime s ∧ R.agreesAt d z q) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime s ∧ R.agreesAt d z m ∧ K ≤ m.primeFactorsList.length := by
  choose next hnext using h
  let M : ℕ → ℕ := Nat.rec 1 fun _ m => m.lcm (next m)
  have hM (i : ℕ) : 0 < M i ∧ (M i).Coprime s ∧ R.agreesAt d z (M i) := by
    induction i with
    | zero => simp [M, ResidueProfile.agreesAt, Int.modEq_one]
    | succ i ih =>
      have hnextPos := Nat.zero_lt_of_lt (hnext (M i)).1
      refine ⟨Nat.lcm_pos ih.1 hnextPos, ?_, profile_agreesAt_lcm R ih.1 hnextPos ih.2.2 (hnext _).2.2⟩
      have hc := Nat.coprime_mul_iff_left.mpr ⟨ih.2.1, (hnext (M i)).2.1⟩
      exact hc.coprime_dvd_left (Nat.lcm_dvd_mul _ _)
  have hfactor (i : ℕ) : i ≤ (M i).primeFactorsList.length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hstep : M i < M (i+1) :=
        (hnext (M i)).1.trans_le (Nat.le_of_dvd (hM (i+1)).1 (Nat.dvd_lcm_right _ _))
      obtain ⟨q, hq⟩ : M i ∣ M (i+1) := Nat.dvd_lcm_left _ _
      have hqpos : 0 < q := by
        have hh := (hM (i+1)).1
        rw [hq] at hh
        exact Nat.pos_of_mul_pos_left hh
      have hqne : q ≠ 1 := by
        intro he
        rw [hq, he, mul_one] at hstep
        exact (lt_irrefl _) hstep
      have hlenQ : 0 < q.primeFactorsList.length := by
        by_contra! hn
        have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
        apply hqne
        have he := Nat.prod_primeFactorsList hqpos.ne'
        simpa [hnil] using he.symm
      rw [hq, (Nat.perm_primeFactorsList_mul (hM i).1.ne' hqpos.ne').length_eq, List.length_append]
      omega
  exact ⟨M K, (hM K).1, (hM K).2.1, (hM K).2.2, hfactor K⟩

private theorem factorList_length_le_filter_of_dvd_of_coprime {q Y w : ℕ} (hY : 0 < Y)
    (hq : 0 < q) (hd : q ∣ Y) (hc : q.Coprime w) :
    q.primeFactorsList.length ≤ (Y.primeFactorsList.filter (fun p => decide (p.Coprime w))).length := by
  obtain ⟨t, ht⟩ := hd
  have htp : 0 < t := by rw [ht] at hY; exact Nat.pos_of_mul_pos_left hY
  have hp := Nat.perm_primeFactorsList_mul hq.ne' htp.ne'
  have hh := (hp.filter (fun p => decide (p.Coprime w))).length_eq
  rw [← ht, List.filter_append, List.length_append] at hh
  have he : (q.primeFactorsList.filter (fun p => decide (p.Coprime w))) = q.primeFactorsList := by
    apply List.filter_eq_self.mpr
    exact fun p hp => decide_eq_true (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactorsList hp))
  rw [hh, he]
  exact Nat.le_add_right _ _

open Filter in
/-- A compatible profile on the row-extension progression of a fixed diagram
forces growth if it agrees with the arm factorization's rational value at
unbounded moduli coprime to the interior count after common factors are removed. -/
theorem tendsto_fiber_along_profile_of_normalized_arm_agreement {ι : Type*} {l : Filter ι}
    {f : ι → ℕ} (R : ResidueProfile) (μ : YoungDiagram) (hμ : 0 < μ.colLen 0)
    (g : ℕ)
    (hg : Tendsto f l atTop)
    (hprofile : ∀ m : ℕ, 0 < m → ∀ᶠ i in l, f i % m = R.value m) :
    let u := subdiagramCount (dropFirstRow μ)
    let v := subdiagramCount (dropFirstCol μ)
    let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
    let z := (w:ℤ)*subdiagramCount μ - (u:ℤ)*v
    g ∣ u → g ∣ v → g ∣ w → subdiagramCount μ % u = R.value u →
    (∀ B : ℕ, ∃ q : ℕ, B < q ∧ q.Coprime (w/g) ∧ R.agreesAt w z q) →
    Tendsto (fun i => Set.ncard {ν : YoungDiagram | subdiagramCount ν = f i}) l atTop := by
  dsimp only
  intro hgu hgv hgw hseed h
  let u := subdiagramCount (dropFirstRow μ)
  let v := subdiagramCount (dropFirstCol μ)
  let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
  let z := (w:ℤ)*subdiagramCount μ - (u:ℤ)*v
  have hu : 0 < u := count_pos _
  have hv : 0 < v := count_pos _
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgu hu
  let reserve := v/g
  have hreserve : v/g ≤ (2:ℕ)^reserve := (Nat.lt_pow_self (by decide)).le
  -- The fixed factor u*g can absorb at most this many prime factors of q.
  let extra := (u*g).primeFactorsList.length
  apply tendsto_atTop.mpr
  intro k
  obtain ⟨q, hq, hcop, hagr, hlen⟩ := exists_agreement_modulus_with_many_factors R w
    (w/g) ((w/g).totient*k+reserve+extra) z h
  have hsize : ∀ᶠ i in l, subdiagramCount μ ≤ f i := (tendsto_atTop.mp hg) _
  filter_upwards [hsize, hprofile u hu, hprofile q hq] with i hbig hru hrq
  have hmod : subdiagramCount μ ≡ f i [MOD u] := hseed.trans hru.symm
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' hbig).mp hmod
  have hcount : subdiagramCount μ + a*u = f i := by
    rw [mul_comm, ← ha]
    exact Nat.add_sub_of_le hbig
  let y := v+w*a
  have hy : 0 < y := hv.trans_le (Nat.le_add_right _ _)
  have hnr : f i ≡ R.value q [MOD q] := hrq.trans (Nat.mod_eq_of_lt (R.value_lt _ hq)).symm
  have he := ((Int.natCast_modEq_iff.mpr hnr).mul_left (w:ℤ)).trans hagr
  have hdiv := Int.modEq_iff_dvd.mp he.symm
  have hclear : (w:ℤ)*(f i:ℤ)-z = (u:ℤ)*(y:ℤ) := by
    have hc : (subdiagramCount μ:ℤ)+(a:ℤ)*(u:ℤ) = (f i:ℤ) := by exact_mod_cast hcount
    dsimp only [z,y]
    push_cast
    linear_combination -(w:ℤ)*hc
  rw [hclear] at hdiv
  have hgy : g ∣ y := Nat.dvd_add hgv (hgw.trans (dvd_mul_right w a))
  have hmul : g*(y/g) = y := Nat.mul_div_cancel' hgy
  have hdivN : q ∣ (u*g)*(y/g) := by
    rw [mul_assoc, hmul]
    exact_mod_cast hdiv
  have hY : 0 < y/g := Nat.div_pos (Nat.le_of_dvd hy hgy) hgpos
  have hU : 0 < u*g := Nat.mul_pos hu hgpos
  have hlen' := hlen.trans
    (factorList_length_le_filter_of_dvd_of_coprime (Nat.mul_pos hU hY) hq hdivN hcop)
  have hadd := ((Nat.perm_primeFactorsList_mul hU.ne' hY.ne').filter
    (fun p => decide (p.Coprime (w/g)))).length_eq
  rw [List.filter_append, List.length_append] at hadd
  rw [hadd] at hlen'
  have hfixed := List.length_filter_le (fun p => decide (p.Coprime (w/g))) (u*g).primeFactorsList
  change ((u*g).primeFactorsList.filter _).length ≤ extra at hfixed
  have hfactor : (w/g).totient*k+reserve ≤
      ((y/g).primeFactorsList.filter (fun p => decide (p.Coprime (w/g)))).length := by omega
  have hlarge := arm_extension_inner_fiber_ge_of_normalized_factors μ hμ a 0 k reserve g
    hgu hgv hgw hreserve hfactor
  have heq : subdiagramCount (extendRow (extendCol μ 0) a) = f i := by
    rw [extendCol_zero_eq, subdiagramCount_extendRow]
    exact hcount
  rw [heq] at hlarge
  exact (Nat.le_succ k).trans
    (hlarge.trans (Set.ncard_le_ncard (fun _ hν => hν.1) (subdiagramCount_fiber_finite _)))

open Filter in
/-- A compatible profile on the row-extension progression of a fixed diagram
forces growth if it agrees with the arm factorization's rational value at
unbounded moduli coprime to the two fixed scales. -/
theorem tendsto_fiber_along_profile_of_unbounded_arm_agreement {ι : Type*} {l : Filter ι}
    {f : ι → ℕ} (R : ResidueProfile) (μ : YoungDiagram) (hμ : 0 < μ.colLen 0)
    (hg : Tendsto f l atTop)
    (hprofile : ∀ m : ℕ, 0 < m → ∀ᶠ i in l, f i % m = R.value m) :
    let u := subdiagramCount (dropFirstRow μ)
    let v := subdiagramCount (dropFirstCol μ)
    let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
    let z := (w:ℤ)*subdiagramCount μ - (u:ℤ)*v
    subdiagramCount μ % u = R.value u →
    (∀ B : ℕ, ∃ q : ℕ, B < q ∧ q.Coprime (u*w) ∧ R.agreesAt w z q) →
    Tendsto (fun i => Set.ncard {ν : YoungDiagram | subdiagramCount ν = f i}) l atTop := by
  intro u v w z hseed h
  apply tendsto_fiber_along_profile_of_normalized_arm_agreement R μ hμ 1 hg hprofile
    (one_dvd _) (one_dvd _) (one_dvd _) hseed
  intro B
  obtain ⟨q, hq, hcop, hagr⟩ := h B
  exact ⟨q, hq, by simpa only [Nat.div_one] using (Nat.coprime_mul_iff_right.mp hcop).2, hagr⟩

open Filter in
/-- Any failure of uniform growth yields a compatible profile with finitely many
matched tails and bounded rational agreement for every matching arm progression. -/
theorem exists_profile_obstructing_tail_and_normalized_arm_growth
    (hfail : ¬ Tendsto (fun n : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = n}) atTop atTop) :
    ∃ R : ResidueProfile, {μ : YoungDiagram | profileMatches R μ}.Finite ∧
      ∀ μ : YoungDiagram, 0 < μ.colLen 0 →
        let u := subdiagramCount (dropFirstRow μ)
        let v := subdiagramCount (dropFirstCol μ)
        let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
        let z := (w:ℤ)*subdiagramCount μ - (u:ℤ)*v
        subdiagramCount μ % u = R.value u →
        ∀ g : ℕ, g ∣ u → g ∣ v → g ∣ w →
          ∃ B : ℕ, ∀ q : ℕ, B < q → q.Coprime (w/g) → ¬ R.agreesAt w z q := by
  classical
  let A (n : ℕ) := Set.ncard {μ : YoungDiagram | subdiagramCount μ = n}
  change ¬ Tendsto A atTop atTop at hfail
  rw [tendsto_atTop_atTop] at hfail
  push Not at hfail
  obtain ⟨k, hk⟩ := hfail
  choose f hf using hk
  have ht : Tendsto f atTop atTop := tendsto_atTop_atTop.mpr fun B =>
    ⟨B, fun j hj => hj.trans (hf j).1⟩
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (Filter.map f atTop)
  obtain ⟨R, hR⟩ := exists_profile_eventually U
  have hgo : Tendsto (fun n : ℕ => n) (U : Filter ℕ) atTop := by
    change Filter.map id (U : Filter ℕ) ≤ atTop
    rw [Filter.map_id]
    exact hU.trans ht
  have hlow : ∀ᶠ n in (U : Filter ℕ), A n < k := by
    have hh : ∀ᶠ n in Filter.map f atTop, A n < k :=
      Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n => (hf n).2))
    exact hh.filter_mono hU
  have hno : ¬ Tendsto A (U : Filter ℕ) atTop := by
    intro ht'
    obtain ⟨_, hlo, hhi⟩ := (hlow.and (tendsto_atTop.mp ht' k)).exists
    exact (not_le_of_gt hlo) hhi
  refine ⟨R, ?_, ?_⟩
  · by_contra! hinf
    exact hno (tendsto_fiber_along_profile R hinf hgo hR)
  · intro μ hμ
    dsimp only
    intro hseed g hgu hgv hgw
    by_contra! hagree
    exact hno (tendsto_fiber_along_profile_of_normalized_arm_agreement R μ hμ g hgo hR
      hgu hgv hgw hseed hagree)

open Filter in
/-- Any failure of uniform growth yields a compatible profile with finitely many
matched tails and bounded rational agreement for every matching arm progression. -/
theorem exists_profile_obstructing_tail_and_arm_growth
    (hfail : ¬ Tendsto (fun n : ℕ => Set.ncard {μ : YoungDiagram | subdiagramCount μ = n}) atTop atTop) :
    ∃ R : ResidueProfile, {μ : YoungDiagram | profileMatches R μ}.Finite ∧
      ∀ μ : YoungDiagram, 0 < μ.colLen 0 →
        let u := subdiagramCount (dropFirstRow μ)
        let v := subdiagramCount (dropFirstCol μ)
        let w := subdiagramCount (dropFirstCol (dropFirstRow μ))
        let z := (w:ℤ)*subdiagramCount μ - (u:ℤ)*v
        subdiagramCount μ % u = R.value u →
        ∃ B : ℕ, ∀ q : ℕ, B < q → q.Coprime (u*w) → ¬ R.agreesAt w z q := by
  obtain ⟨R, hR, h⟩ := exists_profile_obstructing_tail_and_normalized_arm_growth hfail
  refine ⟨R, hR, ?_⟩
  intro μ hμ u v w z hseed
  obtain ⟨B, hB⟩ := h μ hμ hseed 1 (one_dvd _) (one_dvd _) (one_dvd _)
  refine ⟨B, fun q hq hcop => hB q hq ?_⟩
  rw [Nat.div_one]
  exact (Nat.coprime_mul_iff_right.mp hcop).2

end ArmAgreementGrowth

section ExactArmFibers

private theorem mem_arm_interior {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropFirstCol (dropFirstRow μ) ↔ (i+1, j+1) ∈ μ := by
  simp only [dropFirstCol, YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_dropFirstRow]

private def prependTightCol (δ : YoungDiagram) : YoungDiagram :=
  (prependRow (δ.colLen 0) δ.transpose (YoungDiagram.rowLen_transpose δ 0).le).transpose

private theorem rowLen_prependTightCol_le (δ : YoungDiagram) :
    (prependTightCol δ).rowLen 0 ≤ δ.rowLen 0+1 := by
  apply Nat.le_of_not_gt
  intro h
  have hc := YoungDiagram.mem_iff_lt_rowLen.mpr h
  have hd : (0, δ.rowLen 0) ∈ δ := by
    simpa only [prependTightCol, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
      mem_prependRow_succ] using hc
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hd)

/-- The smallest nonempty diagram with interior `δ` after removal of the first row and column. -/
def armFrame (δ : YoungDiagram) : YoungDiagram :=
  prependRow (δ.rowLen 0+1) (prependTightCol δ) (rowLen_prependTightCol_le δ)

private theorem rowLen_armFrame (δ : YoungDiagram) : (armFrame δ).rowLen 0 = δ.rowLen 0+1 :=
  rowLen_prependRow _ _

private theorem colLen_armFrame (δ : YoungDiagram) : (armFrame δ).colLen 0 = δ.colLen 0+1 := by
  rw [armFrame, mixedMoment_colLen_prependRow _ _ (Nat.zero_lt_succ _), prependTightCol,
    YoungDiagram.colLen_transpose, rowLen_prependRow]

private theorem armFrame_pos (δ : YoungDiagram) : 0 < (armFrame δ).colLen 0 := by
  rw [colLen_armFrame]
  exact Nat.zero_lt_succ _

private theorem armFrame_interior (δ : YoungDiagram) :
    dropFirstCol (dropFirstRow (armFrame δ)) = δ := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_arm_interior, armFrame, mem_prependRow_succ, prependTightCol,
    YoungDiagram.mem_transpose, Prod.swap_prod_mk]

private theorem eq_of_interior_and_arm_lengths {μ ν : YoungDiagram}
    (hr : μ.rowLen 0 = ν.rowLen 0) (hc : μ.colLen 0 = ν.colLen 0)
    (hi : dropFirstCol (dropFirstRow μ) = dropFirstCol (dropFirstRow ν)) : μ = ν := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  cases i with
  | zero => simp only [YoungDiagram.mem_iff_lt_rowLen, hr]
  | succ i =>
    cases j with
    | zero => simp only [YoungDiagram.mem_iff_lt_colLen, hc]
    | succ j => simpa only [← mem_arm_interior] using (show
        (i,j) ∈ dropFirstCol (dropFirstRow μ) ↔ (i,j) ∈ dropFirstCol (dropFirstRow ν) by rw [hi])

private theorem armFrame_width_le {ν δ : YoungDiagram} (hν : 0 < ν.colLen 0)
    (hi : dropFirstCol (dropFirstRow ν) = δ) : (armFrame δ).rowLen 0 ≤ ν.rowLen 0 := by
  rw [rowLen_armFrame]
  apply Nat.le_of_not_gt
  intro h
  have hp : 0 < ν.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hν)
  have hδ : (0, ν.rowLen 0-1) ∈ δ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  rw [← hi, mem_arm_interior, Nat.sub_add_cancel hp] at hδ
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (ν.up_left_mem (Nat.zero_le _) le_rfl hδ))

private theorem armFrame_height_le {ν δ : YoungDiagram} (hν : 0 < ν.colLen 0)
    (hi : dropFirstCol (dropFirstRow ν) = δ) : (armFrame δ).colLen 0 ≤ ν.colLen 0 := by
  rw [colLen_armFrame]
  apply Nat.le_of_not_gt
  intro h
  have hδ : (ν.colLen 0-1, 0) ∈ δ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  rw [← hi, mem_arm_interior, Nat.sub_add_cancel hν] at hδ
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (ν.up_left_mem le_rfl (Nat.zero_le _) hδ))

private theorem rowLen_extend_arms (μ : YoungDiagram) (hμ : 0 < μ.colLen 0) (a b : ℕ) :
    (extendRow (extendCol μ b) a).rowLen 0 = μ.rowLen 0+a := by
  rw [extendRow, rowLen_prependRow, extendCol, YoungDiagram.rowLen_transpose,
    colLen_extendRow_zero_of_pos, YoungDiagram.colLen_transpose]
  rw [YoungDiagram.colLen_transpose]
  exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hμ)

private theorem colLen_extend_arms (μ : YoungDiagram) (hμ : 0 < μ.colLen 0) (a b : ℕ) :
    (extendRow (extendCol μ b) a).colLen 0 = μ.colLen 0+b := by
  rw [colLen_extendRow_zero_of_pos, colLen_extendCol_zero]
  rw [colLen_extendCol_zero]
  exact Nat.add_pos_left hμ _

private theorem armFrame_extend_eq {ν δ : YoungDiagram} (hν : 0 < ν.colLen 0)
    (hi : dropFirstCol (dropFirstRow ν) = δ) :
    extendRow (extendCol (armFrame δ) (ν.colLen 0-(armFrame δ).colLen 0))
      (ν.rowLen 0-(armFrame δ).rowLen 0) = ν := by
  apply eq_of_interior_and_arm_lengths
  · rw [rowLen_extend_arms _ (armFrame_pos δ), Nat.add_sub_of_le (armFrame_width_le hν hi)]
  · rw [colLen_extend_arms _ (armFrame_pos δ), Nat.add_sub_of_le (armFrame_height_le hν hi)]
  · rw [dropFirstCol_dropFirstRow_extend_arms _ (armFrame_pos δ), armFrame_interior, hi]

/-- Each nonempty diagram with a fixed interior is determined by its two arm increments. -/
noncomputable def interiorArmEquiv (δ : YoungDiagram) :
    (ℕ × ℕ) ≃ {ν : YoungDiagram // 0 < ν.colLen 0 ∧ dropFirstCol (dropFirstRow ν) = δ} where
  toFun p := ⟨extendRow (extendCol (armFrame δ) p.2) p.1, by
    rw [colLen_extend_arms _ (armFrame_pos δ),
      dropFirstCol_dropFirstRow_extend_arms _ (armFrame_pos δ), armFrame_interior]
    exact ⟨Nat.add_pos_left (armFrame_pos δ) _, rfl⟩⟩
  invFun ν := (ν.val.rowLen 0-(armFrame δ).rowLen 0, ν.val.colLen 0-(armFrame δ).colLen 0)
  left_inv p := by
    apply Prod.ext
    · change (extendRow (extendCol (armFrame δ) p.2) p.1).rowLen 0-(armFrame δ).rowLen 0 = p.1
      rw [rowLen_extend_arms _ (armFrame_pos δ), Nat.add_sub_cancel_left]
    · change (extendRow (extendCol (armFrame δ) p.2) p.1).colLen 0-(armFrame δ).colLen 0 = p.2
      rw [colLen_extend_arms _ (armFrame_pos δ), Nat.add_sub_cancel_left]
  right_inv ν := Subtype.ext (armFrame_extend_eq ν.property.1 ν.property.2)

/-- The ordered factor pairs for a given count and interior. -/
def InteriorArmFactorPairs (δ : YoungDiagram) (n : ℕ) : Set (ℕ × ℕ) :=
  let μ := armFrame δ
  let u := subdiagramCount (dropFirstRow μ)
  let v := subdiagramCount (dropFirstCol μ)
  let w := subdiagramCount δ
  {p | u ≤ p.1 ∧ v ≤ p.2 ∧ u ≡ p.1 [MOD w] ∧ v ≡ p.2 [MOD w] ∧
    w*n + u*v = w*subdiagramCount μ + p.1*p.2}

/-- Counting diagrams with a prescribed interior is exactly counting ordered factor pairs. -/
theorem ncard_interior_fiber_eq_arm_factor_pairs (δ : YoungDiagram) (n : ℕ) :
    Set.ncard {ν : YoungDiagram | subdiagramCount ν = n ∧ 0 < ν.colLen 0 ∧
      dropFirstCol (dropFirstRow ν) = δ} = (InteriorArmFactorPairs δ n).ncard := by
  let μ := armFrame δ
  let u := subdiagramCount (dropFirstRow μ)
  let v := subdiagramCount (dropFirstCol μ)
  let w := subdiagramCount δ
  have hw : 0 < w := count_pos _
  have hc (a b : ℕ) :
      w*subdiagramCount (extendRow (extendCol μ b) a) + u*v =
        w*subdiagramCount μ+(u+w*b)*(v+w*a) := by
    rw [subdiagramCount_extend_arms μ (armFrame_pos δ)]
    change w*(subdiagramCount μ + a*u + b*v + a*b*subdiagramCount (dropFirstCol (dropFirstRow μ))) + u*v = _
    rw [show dropFirstCol (dropFirstRow μ) = δ from armFrame_interior δ]
    change w*(subdiagramCount μ + a*u + b*v + a*b*w) + u*v = _
    ring
  let S : Set YoungDiagram := {ν | subdiagramCount ν = n ∧ 0 < ν.colLen 0 ∧
    dropFirstCol (dropFirstRow ν) = δ}
  let arm (ν : S) := (interiorArmEquiv δ).symm ⟨ν.val, ν.property.2⟩
  have ha (ν : S) : extendRow (extendCol μ (arm ν).2) (arm ν).1 = ν.val :=
    congrArg Subtype.val ((interiorArmEquiv δ).apply_symm_apply ⟨ν.val, ν.property.2⟩)
  let f (ν : S) : InteriorArmFactorPairs δ n :=
    ⟨(u + w*(arm ν).2, v + w*(arm ν).1), by
      refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, ?_, ?_, ?_⟩
      · change u ≡ u+w*(arm ν).2 [MOD w]
        exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
      · change v ≡ v+w*(arm ν).1 [MOD w]
        exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
      · have h := hc (arm ν).1 (arm ν).2
        rw [ha ν, ν.property.1] at h
        exact h⟩
  have hfinj : Function.Injective f := by
    intro ν η he
    have hx := congrArg (fun p : InteriorArmFactorPairs δ n => p.val.1) he
    have hy := congrArg (fun p : InteriorArmFactorPairs δ n => p.val.2) he
    change u+w*(arm ν).2 = u+w*(arm η).2 at hx
    change v+w*(arm ν).1 = v+w*(arm η).1 at hy
    have h := Prod.ext (Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel hy))
      (Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel hx))
    apply Subtype.ext
    rw [← ha ν, ← ha η, h]
  have hfsurj : Function.Surjective f := by
    rintro ⟨⟨x,y⟩,hx,hy,hxm,hym,hxy⟩
    obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hx).mp hxm
    obtain ⟨a,ha'⟩ := (Nat.modEq_iff_dvd' hy).mp hym
    change x-u = w*b at hb
    change y-v = w*a at ha'
    change u ≤ x at hx
    change v ≤ y at hy
    have hxu : x = u+w*b := by omega
    have hyv : y = v+w*a := by omega
    change w*n+u*v = w*subdiagramCount μ+x*y at hxy
    rw [hxu, hyv] at hxy
    have hν := Nat.eq_of_mul_eq_mul_left hw (Nat.add_right_cancel ((hc a b).trans hxy.symm))
    let ν := interiorArmEquiv δ (a,b)
    have hcount : subdiagramCount ν.val = n := hν
    let i : S := ⟨ν.val, hcount, ν.property⟩
    refine ⟨i, Subtype.ext ?_⟩
    have h : arm i = (a,b) := (interiorArmEquiv δ).symm_apply_apply (a,b)
    change (u+w*(arm i).2, v+w*(arm i).1) = (x,y)
    rw [h, hxu, hyv]
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩)

end ExactArmFibers

section BalancedArmFibers

/-- When both starting arm values are multiples of the interior count, the arm
congruences disappear after division, leaving only the lower bounds on the factors. -/
theorem ncard_interior_fiber_eq_unrestricted_factor_pairs (δ : YoungDiagram)
    (U V z M : ℕ)
    (hu : subdiagramCount (dropFirstRow (armFrame δ)) = subdiagramCount δ * U)
    (hv : subdiagramCount (dropFirstCol (armFrame δ)) = subdiagramCount δ * V)
    (hc : subdiagramCount (armFrame δ) = z + subdiagramCount δ * U * V) :
    Set.ncard {ν : YoungDiagram | subdiagramCount ν = z + subdiagramCount δ * M ∧
      0 < ν.colLen 0 ∧ dropFirstCol (dropFirstRow ν) = δ} =
      Set.ncard {p : ℕ × ℕ | U ≤ p.1 ∧ V ≤ p.2 ∧ p.1*p.2 = M} := by
  rw [ncard_interior_fiber_eq_arm_factor_pairs]
  let w := subdiagramCount δ
  have hw : 0 < w := count_pos _
  let N := z + w*M
  let S : Set (ℕ × ℕ) := {p | U ≤ p.1 ∧ V ≤ p.2 ∧ p.1*p.2 = M}
  have hmod (a : ℕ) : w*a ≡ 0 [MOD w] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right w a)
  have hscaled (x y : ℕ) :
      (w*x,w*y) ∈ InteriorArmFactorPairs δ N ↔ (x,y) ∈ S := by
    change (_ ≤ w*x ∧ _ ≤ w*y ∧ _ ≡ w*x [MOD w] ∧ _ ≡ w*y [MOD w] ∧
      w*N + _*_ = w*subdiagramCount (armFrame δ)+(w*x)*(w*y)) ↔ _
    rw [hu, hv, hc]
    have hleft : w*N+(w*U)*(w*V) = w*(z+w*U*V)+(w*w)*M := by
      dsimp [N]
      ring
    have hright : w*(z+w*U*V)+(w*x)*(w*y) = w*(z+w*U*V)+(w*w)*(x*y) := by ring
    rw [hleft, hright, Nat.add_left_cancel_iff]
    constructor
    · rintro ⟨hx, hy, _, _, he⟩
      exact ⟨Nat.le_of_mul_le_mul_left hx hw, Nat.le_of_mul_le_mul_left hy hw,
        (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hw hw) he).symm⟩
    · rintro ⟨hx, hy, he⟩
      exact ⟨Nat.mul_le_mul_left w hx, Nat.mul_le_mul_left w hy, (hmod U).trans (hmod x).symm,
        (hmod V).trans (hmod y).symm,
        congrArg ((w*w) * ·) he.symm⟩
  let f (p : S) : InteriorArmFactorPairs δ N :=
    ⟨(w*p.val.1,w*p.val.2), (hscaled p.val.1 p.val.2).mpr p.property⟩
  have hinj : Function.Injective f := by
    intro p q h
    have hx := congrArg (fun s : InteriorArmFactorPairs δ N => s.val.1) h
    have hy := congrArg (fun s : InteriorArmFactorPairs δ N => s.val.2) h
    exact Subtype.ext (Prod.ext
      (Nat.eq_of_mul_eq_mul_left hw hx) (Nat.eq_of_mul_eq_mul_left hw hy))
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨x,y⟩, hxy⟩
    have hx : w*U ≡ x [MOD w] := hu ▸ hxy.2.2.1
    have hy : w*V ≡ y [MOD w] := hv ▸ hxy.2.2.2.1
    obtain ⟨a,ha⟩ := Nat.modEq_zero_iff_dvd.mp (hx.symm.trans (hmod U))
    obtain ⟨b,hb⟩ := Nat.modEq_zero_iff_dvd.mp (hy.symm.trans (hmod V))
    subst x y
    exact ⟨⟨(a,b), (hscaled a b).mp hxy⟩, rfl⟩
  simpa only [Nat.card_coe_set_eq] using
    (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

/-- An arbitrary power divisor gives a linearly growing number of distinct
completions when the arm congruences both reduce to divisibility. -/
theorem interior_fiber_ge_of_balanced_power_dvd (δ : YoungDiagram) (U V z M q A B k : ℕ)
    (hu : subdiagramCount (dropFirstRow (armFrame δ)) = subdiagramCount δ * U)
    (hv : subdiagramCount (dropFirstCol (armFrame δ)) = subdiagramCount δ * V)
    (hc : subdiagramCount (armFrame δ) = z + subdiagramCount δ * U * V)
    (hq : 1 < q) (hM : 0 < M) (hA : U ≤ q^A) (hB : V ≤ q^B)
    (hd : q^(A+k+B) ∣ M) :
    k+1 ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = z + subdiagramCount δ * M ∧
      0 < ν.colLen 0 ∧ dropFirstCol (dropFirstRow ν) = δ} := by
  rw [ncard_interior_fiber_eq_unrestricted_factor_pairs δ U V z M hu hv hc]
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ht; omega)
  let S : Set (ℕ × ℕ) := {p | U ≤ p.1 ∧ V ≤ p.2 ∧ p.1*p.2 = M}
  have hf (i : Fin (k+1)) : (q^(A+i.val), q^(k-i.val+B)*t) ∈ S := by
    have hi : i.val ≤ k := by omega
    refine ⟨hA.trans (Nat.pow_le_pow_right (by omega) (by omega)),
      hB.trans ((Nat.pow_le_pow_right (by omega) (by omega : B ≤ k-i.val+B)).trans
        (Nat.le_mul_of_pos_right _ htpos)), ?_⟩
    change q^(A+i.val)*(q^(k-i.val+B)*t) = M
    rw [← mul_assoc, ← pow_add, show A+i.val+(k-i.val+B) = A+k+B by omega, ← ht]
  let f (i : Fin (k+1)) : S := ⟨_, hf i⟩
  have hsub : S ⊆ (Finset.range (M+1) ×ˢ Finset.range (M+1) : Finset (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ ⟨_,_,he⟩
    change a*b = M at he
    have ha : a ≤ M := Nat.le_of_dvd hM ⟨b,he.symm⟩
    have hb : b ≤ M := Nat.le_of_dvd hM ⟨a,by rw [mul_comm,he]⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  let : Finite S := (Finset.finite_toSet _ |>.subset hsub).to_subtype
  have hinj : Function.Injective f := by
    intro i j e
    have h : q^(A+i.val) = q^(A+j.val) := congrArg (fun p : S => p.val.1) e
    exact Fin.ext (Nat.add_left_cancel (Nat.pow_right_injective hq h))
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hinj

end BalancedArmFibers

section ArmCovariance

open scoped FinsetFamily

private theorem dropFirstRow_dropFirstCol (ν : YoungDiagram) :
    dropFirstRow (dropFirstCol ν) = dropFirstCol (dropFirstRow ν) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [dropFirstCol, YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_dropFirstRow]

private theorem rowLen_dropFirstCol (ν : YoungDiagram) :
    (dropFirstCol ν).rowLen 0 = ν.rowLen 0-1 := by
  rw [dropFirstCol, YoungDiagram.rowLen_transpose, colLen_dropFirstRow, YoungDiagram.colLen_transpose]

/-- The shift in the arm factorization is the covariance numerator of the interior
in the transposed orientation. In particular, it is independent of both arm lengths. -/
theorem arm_shift_eq_interior_covariance (ν : YoungDiagram) (hν : 0 < ν.colLen 0) :
    let τ := dropFirstRow ν
    let κ := dropFirstCol ν
    let δ := dropFirstCol τ
    (subdiagramCount δ : ℤ) * subdiagramCount ν -
      (subdiagramCount τ : ℤ) * subdiagramCount κ = rowColumnCovarianceNumerator δ.transpose := by
  intro τ κ δ
  let σ := δ.transpose
  let H := τ.transpose.rowLen 0
  let W := ν.rowLen 0
  let w := subdiagramCount δ
  let u := subdiagramCount τ
  let v := subdiagramCount κ
  let S := firstRowSum σ
  let A := firstRowSum δ
  let B := rowColumnMoment σ
  have hσ : dropFirstRow τ.transpose = σ := by
    simp only [σ, δ, dropFirstCol, YoungDiagram.transpose_transpose]
  obtain ⟨hH, eH⟩ := exists_prepend_of_fixed_lower_diagram hσ
  change σ.rowLen 0 ≤ H at hH
  have eτ : (prependRow H σ hH).transpose = τ :=
    (congrArg YoungDiagram.transpose eH).trans (YoungDiagram.transpose_transpose τ)
  have hκ : dropFirstRow κ = δ := dropFirstRow_dropFirstCol ν
  obtain ⟨hK, eK⟩ := exists_prepend_of_fixed_lower_diagram hκ
  have hposW : 0 < W := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hν)
  have hwidth : κ.rowLen 0 + 1 = W := by
    change (dropFirstCol ν).rowLen 0 + 1 = ν.rowLen 0
    rw [rowLen_dropFirstCol, Nat.sub_add_cancel hposW]
  have hu : u + S = (H+1)*w := by
    have h := subdiagramCount_prependRow_add_firstRowSum σ hH
    rw [eH, subdiagramCount_transpose] at h
    simpa only [u,S,w,σ,subdiagramCount_transpose] using h
  have hv : v + A = W*w := by
    have h := subdiagramCount_prependRow_add_firstRowSum δ hK
    rw [eK, hwidth] at h
    exact h
  have hC : subdiagramCount ν + firstRowSum τ = (W+1)*u := by
    have h := subdiagramCount_prependRow_add_firstRowSum τ (dropFirstRow_fits ν)
    rw [prepend_dropFirstRow rfl (dropFirstRow_fits ν)] at h
    exact h
  have hM : firstRowSum τ + 1 + S + B = (H+1)*(w+A) := by
    have h := firstRowSum_transpose_prependRow_mixed_moment σ hH
    rw [eτ] at h
    simpa only [S,B,w,A,σ,subdiagramCount_transpose, YoungDiagram.transpose_transpose] using h
  have huZ : (u:ℤ) + S = ((H:ℤ)+1)*w := by exact_mod_cast hu
  have hvZ : (v:ℤ) + A = (W:ℤ)*w := by exact_mod_cast hv
  have hCZ : (subdiagramCount ν:ℤ) + (firstRowSum τ:ℤ) = ((W:ℤ)+1)*u := by exact_mod_cast hC
  have hMZ : (firstRowSum τ:ℤ) + 1 + S + B = ((H:ℤ)+1)*((w:ℤ)+A) := by exact_mod_cast hM
  have hz : rowColumnCovarianceNumerator δ.transpose = (w:ℤ)*((B:ℤ)+1)-(S:ℤ)*A := by
    simp only [rowColumnCovarianceNumerator, B, w, σ, S, A, subdiagramCount_transpose,
      YoungDiagram.transpose_transpose]
  rw [hz]
  change (w:ℤ)*subdiagramCount ν-(u:ℤ)*v = _
  linear_combination (w:ℤ)*hCZ - (u:ℤ)*hvZ - (w:ℤ)*hMZ + ((w:ℤ)+A)*huZ

/-- First-row and first-column lengths are positively associated under the uniform
measure on subdiagrams. The affine shift is therefore at least one after scaling. -/
theorem count_le_rowColumnCovarianceNumerator (δ : YoungDiagram) :
    (subdiagramCount δ : ℤ) ≤ rowColumnCovarianceNumerator δ := by
  classical
  let s := subdiagramFinset δ
  have hi : s ⊼ s ⊆ s := by
    intro a ha
    obtain ⟨b,hb,c,_,rfl⟩ := Finset.mem_infs.mp ha
    exact mem_subdiagramFinset.mpr (inf_le_left.trans (mem_subdiagramFinset.mp hb))
  have hs : s ⊻ s ⊆ s := by
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_sups.mp ha
    exact mem_subdiagramFinset.mpr (sup_le (mem_subdiagramFinset.mp hb) (mem_subdiagramFinset.mp hc))
  have hf (a b : YoungDiagram) : a.rowLen 0 * b.colLen 0 ≤ (1:ℕ) *
      ((a ⊔ b).rowLen 0 * (a ⊔ b).colLen 0) := by
    rw [one_mul]
    apply Nat.mul_le_mul (rowLen_mono le_sup_left 0)
    simp only [← YoungDiagram.rowLen_transpose]
    exact rowLen_mono (YoungDiagram.transposeOrderIso.monotone le_sup_right) 0
  have hh := four_functions_theorem (fun (a : YoungDiagram) => a.rowLen 0) (fun a => a.colLen 0)
    (1 : YoungDiagram → ℕ) (fun a => a.rowLen 0 * a.colLen 0)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) zero_le_one (fun _ => Nat.zero_le _)
    (by simpa only [Pi.one_apply] using hf) s s
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  have h : firstRowSum δ * firstRowSum δ.transpose ≤ subdiagramCount δ * rowColumnMoment δ := by
    rw [firstRowSum_transpose, firstRowSum]
    apply hh.trans
    rw [rowColumnMoment, ← card_subdiagramFinset]
    exact Nat.mul_le_mul (Finset.card_le_card hi) (Finset.sum_le_sum_of_subset hs)
  have hZ : (firstRowSum δ : ℤ) * firstRowSum δ.transpose ≤
      (subdiagramCount δ : ℤ) * rowColumnMoment δ := by exact_mod_cast h
  unfold rowColumnCovarianceNumerator
  linarith [mul_add (subdiagramCount δ : ℤ) (rowColumnMoment δ : ℤ) 1]

end ArmCovariance

/-- The product condition on the pair depends on the count and the covariance of the interior. -/
theorem interiorArmFactorPairs_iff_covariance (δ : YoungDiagram) (n : ℕ) (p : ℕ × ℕ) :
    let μ := armFrame δ
    let u := subdiagramCount (dropFirstRow μ)
    let v := subdiagramCount (dropFirstCol μ)
    let w := subdiagramCount δ
    p ∈ InteriorArmFactorPairs δ n ↔
      u ≤ p.1 ∧ v ≤ p.2 ∧ u ≡ p.1 [MOD w] ∧ v ≡ p.2 [MOD w] ∧
        (p.1 : ℤ) * p.2 = (w : ℤ) * n - rowColumnCovarianceNumerator δ.transpose := by
  intro μ u v w
  have hz := arm_shift_eq_interior_covariance (armFrame δ) (armFrame_pos δ)
  dsimp only at hz
  rw [armFrame_interior] at hz
  change (w:ℤ)*subdiagramCount μ-(u:ℤ)*v = _ at hz
  change (u ≤ p.1 ∧ v ≤ p.2 ∧ u ≡ p.1 [MOD w] ∧ v ≡ p.2 [MOD w] ∧
    w*n+u*v = w*subdiagramCount μ+p.1*p.2) ↔ _
  constructor
  · rintro ⟨hx,hy,hxm,hym,hp⟩
    refine ⟨hx,hy,hxm,hym,?_⟩
    have hpZ : (w:ℤ)*n+(u:ℤ)*v = (w:ℤ)*subdiagramCount μ+(p.1:ℤ)*p.2 := by exact_mod_cast hp
    linear_combination -hz - hpZ
  · rintro ⟨hx,hy,hxm,hym,hp⟩
    refine ⟨hx,hy,hxm,hym,?_⟩
    have hpZ : (w:ℤ)*n+(u:ℤ)*v = (w:ℤ)*subdiagramCount μ+(p.1:ℤ)*p.2 := by
      linear_combination -hz - hp
    exact_mod_cast hpZ

/-- All interiors that can occur at a given subdiagram count, as bounded by the count
of their smallest nonempty completion. -/
noncomputable def candidateArmInteriors (n : ℕ) : Finset YoungDiagram := by
  classical
  exact ((Finset.range (n+1)).biUnion fun m => (subdiagramCount_fiber_finite m).toFinset).filter
    fun δ => subdiagramCount (armFrame δ) ≤ n

private theorem mem_candidateArmInteriors {δ : YoungDiagram} {n : ℕ}
    (h : subdiagramCount (armFrame δ) ≤ n) : δ ∈ candidateArmInteriors n := by
  classical
  have hle : δ ≤ armFrame δ := by
    rintro ⟨i,j⟩ hδ
    have hδ' : (i,j) ∈ dropFirstCol (dropFirstRow (armFrame δ)) := by
      rw [armFrame_interior]
      exact hδ
    have hcell : (i+1,j+1) ∈ armFrame δ := mem_arm_interior.mp hδ'
    exact (armFrame δ).up_left_mem (Nat.le_succ i) (Nat.le_succ j) hcell
  have hc : subdiagramCount δ ≤ subdiagramCount (armFrame δ) :=
    Set.ncard_le_ncard (fun _ hν => hν.trans hle) (subdiagrams_finite _)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨subdiagramCount δ, Finset.mem_range.mpr ?_, ?_⟩, h⟩
  · exact Nat.lt_succ_of_le (hc.trans h)
  · simp

/-- For `n > 1` the entire counting fiber splits into exact arithmetic counts of
factor pairs over a finite set of candidate interiors. -/
theorem subdiagramCount_fiber_eq_sum_interior_factors {n : ℕ} (hn : 1 < n) :
    Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} =
      ∑ δ ∈ candidateArmInteriors n, (InteriorArmFactorPairs δ n).ncard := by
  classical
  let F := (subdiagramCount_fiber_finite n).toFinset
  let interior (ν : YoungDiagram) := dropFirstCol (dropFirstRow ν)
  have hνpos {ν : YoungDiagram} (hc : subdiagramCount ν = n) : 0 < ν.colLen 0 := by
    by_contra! h
    have hbot : ν.transpose = ⊥ := mixedMoment_bot_of_rowLen_zero (by
      rw [YoungDiagram.rowLen_transpose]
      exact Nat.eq_zero_of_le_zero h)
    have he := subdiagramCount_transpose ν
    rw [hbot, subdiagramCount_bot, hc] at he
    omega
  have hF (ν : YoungDiagram) : ν ∈ F ↔ subdiagramCount ν = n := by simp [F]
  have hmaps (ν : YoungDiagram) (hν : ν ∈ F) : interior ν ∈ candidateArmInteriors n := by
    have hc := (hF ν).mp hν
    have hνp := hνpos hc
    let δ := interior ν
    let μ := armFrame δ
    let a := ν.rowLen 0 - μ.rowLen 0
    let b := ν.colLen 0 - μ.colLen 0
    have he : extendRow (extendCol μ b) a = ν := armFrame_extend_eq hνp rfl
    have hcount := subdiagramCount_extend_arms μ (armFrame_pos δ) a b
    rw [he, hc] at hcount
    change δ ∈ candidateArmInteriors n
    apply mem_candidateArmInteriors
    change subdiagramCount μ ≤ n
    omega
  rw [Set.ncard_eq_toFinset_card _ (subdiagramCount_fiber_finite n),
    Finset.card_eq_sum_card_fiberwise (f := interior) hmaps]
  apply Finset.sum_congr rfl
  intro δ _
  have he : (F.filter (fun ν => interior ν = δ) : Set YoungDiagram) =
      {ν : YoungDiagram | subdiagramCount ν = n ∧ 0 < ν.colLen 0 ∧ interior ν = δ} := by
    ext ν
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, hF]
    exact ⟨fun h => ⟨h.1, hνpos h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [← Set.ncard_coe_finset, he]
  exact ncard_interior_fiber_eq_arm_factor_pairs δ n

section ShiftedRowInteriors

/-- A fixed even-width row can occur as the interior without a pre-existing
matching tail. The test uses prime factors of a shift of the target count. -/
theorem row_interior_fiber_ge_of_shifted_factors (n r k reserve : ℕ)
    (hn : r+1 < n) (hreserve : r+1 ≤ 2^reserve)
    (hfactors : (2*r+1).totient*(k+1)+reserve ≤
      ((n-(r+1)).primeFactorsList.filter (fun p => decide (p.Coprime (2*r+1)))).length) :
    k+1 ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n ∧
      dropFirstCol (dropFirstRow ν) = fromRows [2*r]} := by
  classical
  let w := 2*r+1
  let M := n-(r+1)
  let μ := fromRows [w,w]
  have hw : 0 < w := Nat.zero_lt_succ _
  have hμheight : μ.colLen 0 = 2 := colLen_replicated_rows w 2 hw
  have hμ : 0 < μ.colLen 0 := hμheight.symm ▸ (by decide : 0 < 2)
  have hint : dropFirstCol (dropFirstRow μ) = fromRows [2*r] := by
    change dropFirstCol (dropFirstRow (fromRows (List.replicate 2 w))) = _
    rw [show 2 = 1+1 by decide, dropFirstRow_replicate]
    exact dropFirstCol_replicate (2*r) 1
  obtain ⟨D, hD, hdiv⟩ := exists_many_unit_divisors_with_large_quotient M w (r+1) (k+1)
    reserve (Nat.sub_pos_of_lt hn) hw hreserve hfactors
  let G := D.erase 1
  have hG : k+1 ≤ G.card := by
    have h := Finset.pred_card_le_card_erase (a := 1) (s := D)
    change D.card - 1 ≤ G.card at h
    omega
  have hex (d : ℕ) (hd : d ∈ G) : ∃ a b : ℕ,
      subdiagramCount (extendRow (extendCol μ b) a) = n ∧ d = w+1+w*b := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
    obtain ⟨hdpos, hdvd, hmod, hquot⟩ := hdiv d hmem
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hdpos).mp hmod.symm
    have htpos : 0 < t := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
      omega
    let b := t-1
    let a := M/d-(r+1)
    have hdEq : d = w+1+w*b := by
      have he : w*b+w = w*t := by
        calc
          w*b+w = w*(b+1) := by ring
          _ = w*t := congrArg (w * ·) (Nat.sub_add_cancel htpos)
      omega
    have haEq : w+1+2*a = 2*(M/d) := by dsimp [w,a]; omega
    refine ⟨a,b,?_ ,hdEq⟩
    have hc := subdiagramCount_two_rows_extended_arms w hw a b
    change 2 * subdiagramCount (extendRow (extendCol μ b) a) = _ at hc
    rw [← hdEq, haEq, mul_assoc, Nat.div_mul_cancel hdvd] at hc
    dsimp [w,M] at hc
    omega
  choose a b hc hb using hex
  let S : Set YoungDiagram := {ν | subdiagramCount ν = n ∧
    dropFirstCol (dropFirstRow ν) = fromRows [2*r]}
  let : Finite S := ((subdiagramCount_fiber_finite n).subset fun _ h => h.1).to_subtype
  let f (d : (G : Set ℕ)) : S :=
    ⟨extendRow (extendCol μ (b d.val d.property)) (a d.val d.property), hc d.val d.property,
      (dropFirstCol_dropFirstRow_extend_arms μ hμ _ _).trans hint⟩
  have hfinj : Function.Injective f := by
    intro d e he
    have hh := congrArg (fun ν : S => ν.val.colLen 0) he
    change (extendRow (extendCol μ (b d.val d.property)) (a d.val d.property)).colLen 0 =
      (extendRow (extendCol μ (b e.val e.property)) (a e.val e.property)).colLen 0 at hh
    rw [colLen_extend_arms μ hμ, colLen_extend_arms μ hμ] at hh
    have hbeq := Nat.add_left_cancel hh
    apply Subtype.ext
    exact (hb d.val d.property).trans ((congrArg (fun b => w+1+w*b) hbeq).trans (hb e.val e.property).symm)
  exact hG.trans (by
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using Nat.card_le_card_of_injective f hfinj)

/-- If a count has small multiplicity, every smaller fixed shift has a bounded
number of prime factors coprime to the corresponding odd modulus. -/
theorem shifted_factors_lt_of_small_fiber (n r k reserve : ℕ) (hn : r+1 < n)
    (hreserve : r+1 ≤ 2^reserve)
    (hsmall : Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} ≤ k) :
    ((n-(r+1)).primeFactorsList.filter (fun p => decide (p.Coprime (2*r+1)))).length <
      (2*r+1).totient*(k+1)+reserve := by
  by_contra! hlarge
  have h := row_interior_fiber_ge_of_shifted_factors n r k reserve hn hreserve hlarge
  have hsub : Set.ncard {ν : YoungDiagram | subdiagramCount ν = n ∧
      dropFirstCol (dropFirstRow ν) = fromRows [2*r]} ≤
      Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} :=
    Set.ncard_le_ncard (fun _ hν => hν.1) (subdiagramCount_fiber_finite n)
  exact (Nat.not_succ_le_self k) (h.trans (hsub.trans hsmall))

/-- The lower bounds from different shifts add, since they construct diagrams
whose interiors have different first-row lengths. -/
theorem sum_shifted_row_interior_bounds (R : Finset ℕ) (n : ℕ) (gain reserve : ℕ → ℕ)
    (hlarge : ∀ r ∈ R, r+1 < n) (hreserve : ∀ r ∈ R, r+1 ≤ 2^(reserve r))
    (hfactors : ∀ r ∈ R, (2*r+1).totient*(gain r+1)+reserve r ≤
      ((n-(r+1)).primeFactorsList.filter (fun p => decide (p.Coprime (2*r+1)))).length) :
    ∑ r ∈ R, (gain r+1) ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} := by
  classical
  let F := (subdiagramCount_fiber_finite n).toFinset
  let interior (ν : YoungDiagram) := dropFirstCol (dropFirstRow ν)
  let w (r : ℕ) := fromRows [2*r]
  let B (δ : YoungDiagram) := F.filter (fun ν => interior ν = δ)
  have hw : Function.Injective w := by
    intro r s h
    have he := congrArg (fun δ : YoungDiagram => δ.rowLen 0) h
    change (fromRows [2*r]).rowLen 0 = (fromRows [2*s]).rowLen 0 at he
    simp only [rowLen_fromRows_cons] at he
    omega
  have hB (r : ℕ) (hr : r ∈ R) : gain r+1 ≤ (B (w r)).card := by
    have he : (B (w r) : Set YoungDiagram) =
        {ν : YoungDiagram | subdiagramCount ν = n ∧ interior ν = w r} := by
      ext ν
      simp [B, F]
    rw [← Set.ncard_coe_finset, he]
    exact row_interior_fiber_ge_of_shifted_factors n r (gain r) (reserve r)
      (hlarge r hr) (hreserve r hr) (hfactors r hr)
  calc
    ∑ r ∈ R, (gain r+1) ≤ ∑ r ∈ R, (B (w r)).card := Finset.sum_le_sum hB
    _ = ∑ δ ∈ R.image w, (B δ).card := (Finset.sum_image (f := fun δ => (B δ).card) (s := R) hw.injOn).symm
    _ = (F.filter (fun ν => interior ν ∈ R.image w)).card :=
      Finset.sum_card_fiberwise_eq_card_filter F (R.image w) interior
    _ ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} :=
      (Set.ncard_eq_toFinset_card _ (subdiagramCount_fiber_finite n)).symm

end ShiftedRowInteriors

section RectangularInteriors

/-- A rectangle of width `w` and height `h`. -/
def rectangle (w h : ℕ) : YoungDiagram := fromRows (List.replicate h w)

private theorem rectangle_frame_eq (w h : ℕ) (hw : 0 < w) (hh : 0 < h) :
    armFrame (rectangle w h) = rectangle (w+1) (h+1) := by
  apply eq_of_interior_and_arm_lengths
  · rw [rowLen_armFrame]
    obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    simp [rectangle, List.replicate_succ]
  · rw [colLen_armFrame]
    unfold rectangle
    rw [colLen_replicated_rows w h hw,
      colLen_replicated_rows (w+1) (h+1) (Nat.zero_lt_succ w)]
  · rw [armFrame_interior]
    exact (congrArg dropFirstCol (dropFirstRow_replicate (w+1) h) |>.trans
      (dropFirstCol_replicate w h)).symm

private theorem rectangle_count (w h : ℕ) : subdiagramCount (rectangle w h) = (w+h).choose h :=
  (rectangle_row_moments h w).1

private theorem rectangle_count_choose_succ_width (w h : ℕ) :
    (w+1) * (w+1+h).choose h = (w+h+1) * (w+h).choose h := by
  have he := Nat.choose_mul_succ_eq (w+h) h
  rw [show w+h+1-h = w+1 by omega] at he
  simpa only [mul_comm, add_right_comm w h 1] using he.symm

private theorem rectangle_count_choose_succ_height (w h : ℕ) :
    (h+1) * (w+(h+1)).choose (h+1) = (w+h+1) * (w+h).choose h := by
  have he := Nat.choose_succ_right_eq (w+h+1) h
  rw [show w+h+1-h = w+1 by omega] at he
  rw [show w+(h+1) = w+h+1 by omega, ← mul_comm _ (h+1), he]
  rw [show (w+h+1).choose h = (w+1+h).choose h by congr 1; omega,
    mul_comm ((w+1+h).choose h) (w+1), rectangle_count_choose_succ_width]

private theorem rectangle_count_choose_succ_both (w h : ℕ) :
    (w+1)*(h+1)*(w+1+(h+1)).choose (h+1) = (w+h+1)*(w+h+2)*(w+h).choose h := by
  rw [mul_assoc, rectangle_count_choose_succ_height (w+1) h,
    show w+1+h+1 = w+h+2 by omega]
  calc
    _ = (w+h+2)*((w+1)*(w+1+h).choose h) := by ring
    _ = _ := by rw [rectangle_count_choose_succ_width]; ring

/-- Adding arbitrary outer arms to a rectangle preserves a scaled binomial divisor.
The formula gives its exact quotient. -/
theorem rectangular_arm_count (w h a b : ℕ) :
    let s := w+h+1
    (w+1)*(h+1)*subdiagramCount (extendRow (extendCol (rectangle (w+1) (h+1)) b) a) =
      (w+h).choose h * ((s+(w+1)*b)*(s+(h+1)*a)+s) := by
  intro s
  let μ := rectangle (w+1) (h+1)
  have hp : 0 < μ.colLen 0 := by
    change 0 < (fromRows (List.replicate (h+1) (w+1))).colLen 0
    rw [colLen_replicated_rows _ _ (Nat.zero_lt_succ _)]
    exact Nat.zero_lt_succ _
  have hr : dropFirstRow μ = rectangle (w+1) h := dropFirstRow_replicate _ _
  have hc : dropFirstCol μ = rectangle w (h+1) := dropFirstCol_replicate _ _
  have hi : dropFirstCol (dropFirstRow μ) = rectangle w h := hr.symm ▸ dropFirstCol_replicate _ _
  rw [subdiagramCount_extend_arms μ hp, hi, hr, hc,
    show μ = rectangle (w+1) (h+1) from rfl, rectangle_count, rectangle_count,
    rectangle_count, rectangle_count]
  have hC := rectangle_count_choose_succ_both w h
  have hU := rectangle_count_choose_succ_width w h
  have hV := rectangle_count_choose_succ_height w h
  dsimp only [s]
  calc
    _ = (w+1)*(h+1)*(w+1+(h+1)).choose (h+1) +
        a*(h+1)*((w+1)*(w+1+h).choose h) +
        b*(w+1)*((h+1)*(w+(h+1)).choose (h+1)) +
        (w+1)*(h+1)*a*b*(w+h).choose h := by ring
    _ = _ := by rw [hC,hU,hV]; ring

private theorem rectangle_strictly_lt_frame (w h : ℕ) :
    rectangle w h < rectangle (w+1) (h+1) := by
  apply lt_of_le_of_ne
  · rintro ⟨i,j⟩ h₁
    have hc := mem_replicated_rows.mp h₁
    exact mem_replicated_rows.mpr ⟨hc.1.trans (Nat.lt_succ_self _), hc.2.trans (Nat.lt_succ_self _)⟩
  · intro he
    have hc : (h,w) ∈ rectangle (w+1) (h+1) :=
      mem_replicated_rows.mpr ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    rw [← he] at hc
    exact (Nat.lt_irrefl h) (mem_replicated_rows.mp hc).1

/-- If the target count is prime, a positive rectangular interior must have its
binomial count divide the product of its two augmented side lengths. -/
theorem binomial_dvd_dimensions_of_prime_rectangular_interior {ν : YoungDiagram} {w h : ℕ}
    (hw : 0 < w) (hh : 0 < h) (hp : (subdiagramCount ν).Prime)
    (hi : dropFirstCol (dropFirstRow ν) = rectangle w h) :
    (w+h).choose h ∣ (w+1)*(h+1) := by
  have hpν : 0 < ν.colLen 0 := by
    have hcell : (0,0) ∈ rectangle w h := mem_replicated_rows.mpr ⟨hh,hw⟩
    rw [← hi, mem_arm_interior] at hcell
    exact YoungDiagram.mem_iff_lt_colLen.mp (ν.up_left_mem (by decide) (by decide) hcell)
  let μ := armFrame (rectangle w h)
  let a := ν.rowLen 0-μ.rowLen 0
  let b := ν.colLen 0-μ.colLen 0
  have he : extendRow (extendCol μ b) a = ν := armFrame_extend_eq hpν hi
  have hdvd : (w+h).choose h ∣ (w+1)*(h+1)*subdiagramCount ν := by
    have hc := rectangular_arm_count w h a b
    rw [← rectangle_frame_eq w h hw hh, he] at hc
    exact ⟨_, hc⟩
  have hlt : (w+h).choose h < subdiagramCount ν := by
    rw [← rectangle_count, ← he]
    have hframe := subdiagramCount_strictMono (rectangle_strictly_lt_frame w h)
    rw [← rectangle_frame_eq w h hw hh] at hframe
    apply hframe.trans_le
    change subdiagramCount μ ≤ subdiagramCount (extendRow (extendCol μ b) a)
    rw [subdiagramCount_extend_arms μ (armFrame_pos _) a b]
    omega
  have hc : (subdiagramCount ν).Coprime ((w+h).choose h) :=
    hp.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.choose_pos (by omega)) h)
  exact hc.symm.dvd_of_dvd_mul_right hdvd

private theorem rectangle_count_ratio_lt_width {w h : ℕ} (hh : 0 < h)
    (hgt : (w+1)*(h+1) < (w+h).choose h) : (w+2)*(h+1) < (w+1+h).choose h := by
  have hh' : w+2 ≤ w+h+1 := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := w+1)
  rw [rectangle_count_choose_succ_width]
  calc
    (w+1)*((w+2)*(h+1)) = (w+2)*((w+1)*(h+1)) := by ring
    _ ≤ (w+h+1)*((w+1)*(h+1)) := Nat.mul_le_mul_right _ hh'
    _ < (w+h+1)*(w+h).choose h := Nat.mul_lt_mul_of_pos_left hgt (Nat.zero_lt_succ _)

private theorem rectangle_count_ratio_lt_height {w h : ℕ} (hw : 0 < w)
    (hgt : (w+1)*(h+1) < (w+h).choose h) : (w+1)*(h+2) < (w+(h+1)).choose (h+1) := by
  have hw' : h+2 ≤ w+h+1 := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := h+1)
  rw [rectangle_count_choose_succ_height]
  calc
    (h+1)*((w+1)*(h+2)) = (h+2)*((w+1)*(h+1)) := by ring
    _ ≤ (w+h+1)*((w+1)*(h+1)) := Nat.mul_le_mul_right _ hw'
    _ < (w+h+1)*(w+h).choose h := Nat.mul_lt_mul_of_pos_left hgt (Nat.zero_lt_succ _)

private theorem rectangle_count_ratio_lt_mono {w h w' h' : ℕ} (hw : 0 < w) (hh : 0 < h)
    (hw' : w ≤ w') (hh' : h ≤ h') (hgt : (w+1)*(h+1) < (w+h).choose h) :
    (w'+1)*(h'+1) < (w'+h').choose h' := by
  have hwidth : (w'+1)*(h+1) < (w'+h).choose h := by
    induction w', hw' using Nat.le_induction with
    | base => exact hgt
    | succ i hi ih => exact rectangle_count_ratio_lt_width hh ih
  induction h', hh' using Nat.le_induction with
  | base => exact hwidth
  | succ i hi ih => exact rectangle_count_ratio_lt_height (hw.trans_le hw') ih

/-- With both side lengths at least two, the only rectangular interiors that can
occur at a prime target are the two orientations of the two-by-four rectangle. -/
theorem prime_rectangular_interior_dimensions {ν : YoungDiagram} {w h : ℕ}
    (hw : 2 ≤ w) (hh : 2 ≤ h) (hp : (subdiagramCount ν).Prime)
    (hi : dropFirstCol (dropFirstRow ν) = rectangle w h) : (w,h) = (2,4) ∨ (w,h) = (4,2) := by
  have hd := binomial_dvd_dimensions_of_prime_rectangular_interior (by omega : 0 < w)
    (by omega : 0 < h) hp hi
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.zero_lt_succ w) (Nat.zero_lt_succ h)) hd
  have hw4 : w ≤ 4 := by
    by_contra! hn
    exact (not_lt_of_ge hle) (rectangle_count_ratio_lt_mono (w := 5) (h := 2)
      (by decide) (by decide) (by omega) hh (by decide))
  have hh4 : h ≤ 4 := by
    by_contra! hn
    exact (not_lt_of_ge hle) (rectangle_count_ratio_lt_mono (w := 2) (h := 5)
      (by decide) (by decide) hw (by omega) (by decide))
  interval_cases w <;> interval_cases h <;>
    first | exact False.elim ((of_decide_eq_false (by rfl)) hd) | decide

end RectangularInteriors

section ClippedRectangles

/-- The rectangle of width `w+1` and height `h+1` with its southeast cell removed. -/
def clippedRectangle (w h : ℕ) : YoungDiagram where
  cells := (rectangle (w+1) (h+1)).cells.erase (h,w)
  isLowerSet := by
    intro y x hxy hy
    change y ∈ (rectangle (w+1) (h+1)).cells.erase (h,w) at hy
    change x ∈ (rectangle (w+1) (h+1)).cells.erase (h,w)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
    have hx := (rectangle (w+1) (h+1)).isLowerSet hxy hmem
    refine Finset.mem_erase.mpr ⟨?_, hx⟩
    rintro rfl
    obtain ⟨i,j⟩ := y
    have hcap : i < h+1 ∧ j < w+1 := mem_replicated_rows.mp hmem
    obtain ⟨hi,hj⟩ : h ≤ i ∧ w ≤ j := hxy
    exact hne (Prod.ext (by omega) (by omega))

private theorem mem_clippedRectangle {w h i j : ℕ} :
    (i,j) ∈ clippedRectangle w h ↔ (i,j) ≠ (h,w) ∧ i < h+1 ∧ j < w+1 := by
  change (i,j) ∈ (rectangle (w+1) (h+1)).cells.erase (h,w) ↔ _
  rw [Finset.mem_erase]
  exact and_congr_right fun _ => mem_replicated_rows

private theorem dropFirstRow_clippedRectangle (w h : ℕ) :
    dropFirstRow (clippedRectangle w (h+1)) = clippedRectangle w h := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_dropFirstRow, mem_clippedRectangle, ne_eq, Prod.mk.injEq, Nat.add_right_cancel_iff,
    Nat.add_lt_add_iff_right]

private theorem dropFirstCol_clippedRectangle (w h : ℕ) :
    dropFirstCol (clippedRectangle (w+1) h) = clippedRectangle w h := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_dropFirstCol, mem_clippedRectangle, ne_eq, Prod.mk.injEq, Nat.add_right_cancel_iff,
    Nat.add_lt_add_iff_right]

private theorem clippedRectangle_count_add_one (w h : ℕ) :
    subdiagramCount (clippedRectangle w h) + 1 = subdiagramCount (rectangle (w+1) (h+1)) := by
  classical
  let μ := rectangle (w+1) (h+1)
  have hcorner : (h,w) ∈ μ := mem_replicated_rows.mpr ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  have he : subdiagramFinset (clippedRectangle w h) = (subdiagramFinset μ).erase μ := by
    ext ν
    simp only [mem_subdiagramFinset, Finset.mem_erase]
    constructor
    · intro hn
      refine ⟨fun hν => ?_, ?_⟩
      · have hd := hn (show (h,w) ∈ ν from hν.symm ▸ hcorner)
        exact (mem_clippedRectangle.mp hd).1 rfl
      · intro x hx
        rcases x with ⟨i,j⟩
        exact mem_replicated_rows.mpr (mem_clippedRectangle.mp (hn hx)).2
    · rintro ⟨hne,hν⟩ ⟨i,j⟩ hx
      refine mem_clippedRectangle.mpr ⟨?_, mem_replicated_rows.mp (hν hx)⟩
      rintro he
      have hc : (h,w) ∈ ν := he ▸ hx
      apply hne (le_antisymm hν ?_)
      rintro ⟨k,l⟩ hk
      obtain ⟨hk',hl'⟩ := mem_replicated_rows.mp hk
      exact ν.up_left_mem (by omega) (by omega) hc
  rw [← card_subdiagramFinset, he, Finset.card_erase_add_one (mem_subdiagramFinset.mpr le_rfl),
    card_subdiagramFinset]

private theorem clippedRectangle_pos (w h : ℕ) (hw : 0 < w) :
    0 < (clippedRectangle w h).colLen 0 := by
  apply YoungDiagram.mem_iff_lt_colLen.mp
  exact mem_clippedRectangle.mpr ⟨fun he => hw.ne' (congrArg Prod.snd he).symm,
    Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩

/-- Cutting off the last cell of the core removes exactly one product of the two
free arm lengths, including the two possible zero extensions. -/
theorem clipped_rectangle_arm_count (w h a b : ℕ) (hw : 0 < w) (hh : 0 < h) :
    subdiagramCount (extendRow (extendCol (clippedRectangle w h) b) a) + (a+1)*(b+1) =
      subdiagramCount (extendRow (extendCol (rectangle (w+1) (h+1)) b) a) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  let μ := rectangle (w+1+1) (h+1+1)
  have hμ : 0 < μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp
      (mem_replicated_rows.mpr ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩)
  change subdiagramCount (extendRow (extendCol (clippedRectangle (w+1) (h+1)) b) a) + _ =
    subdiagramCount (extendRow (extendCol μ b) a)
  rw [subdiagramCount_extend_arms _ (clippedRectangle_pos _ _ (Nat.zero_lt_succ _)),
    subdiagramCount_extend_arms μ hμ]
  dsimp only [μ,rectangle]
  rw [dropFirstRow_clippedRectangle, dropFirstCol_clippedRectangle, dropFirstCol_clippedRectangle,
    dropFirstRow_replicate, dropFirstCol_replicate, dropFirstCol_replicate]
  change _ = subdiagramCount (rectangle (w+1+1) (h+1+1)) +
    a*subdiagramCount (rectangle (w+1+1) (h+1)) +
    b*subdiagramCount (rectangle (w+1) (h+1+1)) +
    a*b*subdiagramCount (rectangle (w+1) (h+1))
  rw [← clippedRectangle_count_add_one, ← clippedRectangle_count_add_one,
    ← clippedRectangle_count_add_one, ← clippedRectangle_count_add_one]
  ring

private theorem exists_linear_modEq (c u n m : ℕ) (hm : 0 < m) (hu : u.Coprime m) :
    ∃ a : ℕ, c + a*u ≡ n [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  let a : ZMod m := ((n : ZMod m)-c) * (u : ZMod m)⁻¹
  refine ⟨a.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hu' := (ZMod.isUnit_iff_coprime u m).mpr hu
  dsimp only [a]
  rw [mul_assoc, ZMod.inv_mul_of_unit _ hu', mul_one]
  ring

private theorem exists_bilinear_modEq (c u v z n m : ℕ) (hm : 0 < m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → ¬ p ∣ z) :
    ∃ a b : ℕ, c+a*u+b*v+a*b*z ≡ n [MOD m] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,0,by simp [Nat.ModEq, Nat.mod_one]⟩
  | prime_pow p e hpp he =>
    have hm' : 0 < p^e := pow_pos hpp.pos _
    by_cases hu : p ∣ u
    · by_cases hv : p ∣ v
      · have hz := hp p hpp hu hv
        have hs : ¬ p ∣ u+z := fun he => hz (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub he hu)
        obtain ⟨a,ha⟩ := exists_linear_modEq (c+v) (u+z) n (p^e) hm'
          ((hpp.coprime_iff_not_dvd.mpr hs).symm.pow_right _)
        refine ⟨a,1,?_⟩
        convert ha using 1
        ring
      · obtain ⟨b,hb⟩ := exists_linear_modEq c v n (p^e) hm'
          ((hpp.coprime_iff_not_dvd.mpr hv).symm.pow_right _)
        exact ⟨0,b,by simpa using hb⟩
    · obtain ⟨a,ha⟩ := exists_linear_modEq c u n (p^e) hm'
        ((hpp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
      exact ⟨a,0,by simpa using ha⟩
  | coprime s t hs ht hst ihs iht =>
    obtain ⟨aₛ,bₛ,hₛ⟩ := ihs (by omega)
    obtain ⟨aₜ,bₜ,hₜ⟩ := iht (by omega)
    let A := Nat.chineseRemainder hst aₛ aₜ
    let B := Nat.chineseRemainder hst bₛ bₜ
    refine ⟨A.val,B.val,(Nat.modEq_and_modEq_iff_modEq_mul hst).mp ⟨?_,?_⟩⟩
    · have h₁ := A.property.1
      have h₂ := B.property.1
      exact ((((h₁.mul_right u).add_left c).add (h₂.mul_right v)).add ((h₁.mul h₂).mul_right z)).trans hₛ
    · have h₁ := A.property.2
      have h₂ := B.property.2
      exact ((((h₁.mul_right u).add_left c).add (h₂.mul_right v)).add ((h₁.mul h₂).mul_right z)).trans hₜ

private theorem clipped_rectangle_no_common_prime (w h : ℕ) (hw : 0 < w) (hh : 0 < h)
    (hcop : w.Coprime h) :
    let μ := clippedRectangle w h
    ∀ p : ℕ, p.Prime → p ∣ subdiagramCount (dropFirstRow μ) →
      p ∣ subdiagramCount (dropFirstCol μ) → ¬ p ∣ subdiagramCount (dropFirstCol (dropFirstRow μ)) := by
  intro μ p hP hU hV hW
  have hmod (a b : ℕ) (hd : p ∣ subdiagramCount (clippedRectangle a b)) :
      (a+1+(b+1)).choose (b+1) ≡ 1 [MOD p] := by
    rw [← rectangle_count, ← clippedRectangle_count_add_one]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  dsimp only [μ] at hU hV hW
  rw [dropFirstRow_clippedRectangle] at hU
  rw [dropFirstCol_clippedRectangle] at hV
  rw [dropFirstRow_clippedRectangle,dropFirstCol_clippedRectangle] at hW
  have h₁ := hmod (w+1) h hU
  have h₂ := hmod w (h+1) hV
  have hc := hmod w h hW
  have hps : p ∣ h+1 := by
    have hu := rectangle_count_choose_succ_width (w+1) (h+1)
    have he₁ := h₁.mul_left (w+1+1)
    have he₂ := hc.mul_left (w+1+(h+1)+1)
    rw [hu, mul_one] at he₁
    rw [mul_one] at he₂
    have he := he₁.symm.trans he₂
    have ht := (Nat.modEq_iff_dvd' (by omega)).mp he
    rwa [show w+1+(h+1)+1-(w+1+1) = h+1 by omega] at ht
  have hpt : p ∣ w+1 := by
    have hv := rectangle_count_choose_succ_height (w+1) (h+1)
    have he₁ := h₂.mul_left (h+1+1)
    have he₂ := hc.mul_left (w+1+(h+1)+1)
    rw [hv, mul_one] at he₁
    rw [mul_one] at he₂
    have he := he₁.symm.trans he₂
    have ht := (Nat.modEq_iff_dvd' (by omega)).mp he
    rwa [show w+1+(h+1)+1-(h+1+1) = w+1 by omega] at ht
  exact hP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpt hps)

/-- Deleting the southeast cell of a rectangular core of coprime interior side
lengths makes its arm counts hit every residue modulo every positive modulus. -/
theorem clipped_rectangle_arms_hit_modEq (w h n m : ℕ) (hw : 0 < w) (hh : 0 < h)
    (hcop : w.Coprime h) (hm : 0 < m) :
    ∃ a b : ℕ, subdiagramCount (extendRow (extendCol (clippedRectangle w h) b) a) ≡ n [MOD m] := by
  let μ := clippedRectangle w h
  obtain ⟨a,b,hab⟩ := exists_bilinear_modEq (subdiagramCount μ)
    (subdiagramCount (dropFirstRow μ)) (subdiagramCount (dropFirstCol μ))
    (subdiagramCount (dropFirstCol (dropFirstRow μ))) n m hm
    (clipped_rectangle_no_common_prime w h hw hh hcop)
  refine ⟨a,b,?_⟩
  change subdiagramCount (extendRow (extendCol μ b) a) ≡ n [MOD m]
  rw [subdiagramCount_extend_arms μ (clippedRectangle_pos w h hw)]
  exact hab

end ClippedRectangles

section PrimeShiftObstruction

private theorem count_lt_dropFirstCol_parent {τ : YoungDiagram} (hτ : 0 < τ.rowLen 0) :
    subdiagramCount (dropFirstCol τ) < subdiagramCount τ := by
  apply subdiagramCount_strictMono
  apply lt_of_le_of_ne
  · rintro ⟨i,j⟩ h
    exact τ.up_left_mem le_rfl (Nat.le_succ _) (mem_dropFirstCol.mp h)
  · intro he
    have h := congrArg (fun μ : YoungDiagram => μ.rowLen 0) he
    rw [rowLen_dropFirstCol] at h
    omega

private theorem count_lt_dropFirstRow_parent {τ : YoungDiagram} (hτ : 0 < τ.colLen 0) :
    subdiagramCount (dropFirstRow τ) < subdiagramCount τ := by
  apply subdiagramCount_strictMono
  apply lt_of_le_of_ne
  · rintro ⟨i,j⟩ h
    exact τ.up_left_mem (Nat.le_succ _) le_rfl (mem_dropFirstRow.mp h)
  · intro he
    have h := congrArg (fun μ : YoungDiagram => μ.colLen 0) he
    rw [colLen_dropFirstRow] at h
    omega

/-- A prime value of the reduced affine shift rules out every nonempty interior
sharing that shift, independently of the size and the residue classes of the interior. -/
theorem no_interior_with_prime_scaled_shift {ν : YoungDiagram} {d z p : ℕ}
    (hd : 0 < d) (hp : p.Prime) (hpd : d < p)
    (hprime : (p : ℤ) = (d : ℤ) * subdiagramCount ν - z) :
    let δ := dropFirstCol (dropFirstRow ν)
    δ ≠ ⊥ →
    (d : ℤ) * rowColumnCovarianceNumerator δ.transpose = (subdiagramCount δ : ℤ) * z → False := by
  intro δ hδ hshift
  let τ := dropFirstRow ν
  let κ := dropFirstCol ν
  let w := subdiagramCount δ
  let u := subdiagramCount τ
  let v := subdiagramCount κ
  have hδpos : 0 < δ.rowLen 0 := Nat.pos_of_ne_zero fun h => hδ (mixedMoment_bot_of_rowLen_zero h)
  have hδcell : (0,0) ∈ δ := YoungDiagram.mem_iff_lt_rowLen.mpr hδpos
  have hcell : (1,1) ∈ ν := mem_arm_interior.mp hδcell
  have hν : 0 < ν.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (ν.up_left_mem (by decide) (by decide) hcell)
  have hτ : 0 < τ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp
    (τ.up_left_mem le_rfl (by decide) (mem_dropFirstRow.mpr hcell))
  have hκ : 0 < κ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (κ.up_left_mem (by decide) le_rfl (mem_dropFirstCol.mpr hcell))
  have hwu : w < u := count_lt_dropFirstCol_parent hτ
  have hwv : w < v := by
    have h := count_lt_dropFirstRow_parent hκ
    change subdiagramCount (dropFirstRow (dropFirstCol ν)) < v at h
    rw [dropFirstRow_dropFirstCol] at h
    exact h
  have hav := arm_shift_eq_interior_covariance ν hν
  change (w:ℤ) * subdiagramCount ν - (u:ℤ)*v = rowColumnCovarianceNumerator δ.transpose at hav
  change (d:ℤ) * rowColumnCovarianceNumerator δ.transpose = (w:ℤ)*z at hshift
  have hproduct : d*(u*v) = w*p := by
    have hZ : (d:ℤ)*((u:ℤ)*v) = (w:ℤ)*p := by
      linear_combination -(d:ℤ)*hav - hshift - (w:ℤ)*hprime
    exact_mod_cast hZ
  have hdiv : p ∣ u*v := (hp.dvd_mul.mp (hproduct ▸ dvd_mul_left p w)).resolve_left
    (fun h => (not_le_of_gt hpd) (Nat.le_of_dvd hd h))
  have hlarge : w*p < u*v := by
    rcases hp.dvd_mul.mp hdiv with hu | hv
    · calc
        w*p = p*w := Nat.mul_comm _ _
        _ < p*v := Nat.mul_lt_mul_of_pos_left hwv hp.pos
        _ ≤ u*v := Nat.mul_le_mul_right _ (Nat.le_of_dvd (count_pos τ) hu)
    · exact (Nat.mul_lt_mul_of_pos_right hwu hp.pos).trans_le
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd (count_pos κ) hv))
  exact (not_le_of_gt hlarge) (hproduct ▸ Nat.le_mul_of_pos_left (u*v) hd)

/-- For every reduced rational shift there are arbitrarily large targets that
have no diagram from any nonempty interior with that shift. -/
theorem arbitrarily_large_counts_avoiding_one_covariance_shift {d z : ℕ}
    (hd : 0 < d) (hc : z.Coprime d) (B : ℕ) :
    ∃ n > B, ∀ ν : YoungDiagram, subdiagramCount ν = n →
      let δ := dropFirstCol (dropFirstRow ν)
      δ ≠ ⊥ →
      (d : ℤ) * rowColumnCovarianceNumerator δ.transpose ≠ (subdiagramCount δ : ℤ) * z := by
  have hz : IsCoprime (z : ℤ) (d : ℤ) := by exact_mod_cast hc
  have hz' : IsCoprime (-(z:ℤ)) (d:ℤ) := hz.neg_left
  obtain ⟨p,hpbig,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (max d (d*B)) hd.ne' hz'
  have hpd : d < p := (le_max_left _ _).trans_lt hpbig
  have hpn : d*B < p := (le_max_right _ _).trans_lt hpbig
  have hmod' : p+z ≡ 0 [MOD d] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_add, Nat.cast_zero, neg_add_cancel] using hmod.add_right (z:ℤ)
  obtain ⟨n,hn⟩ := Nat.modEq_zero_iff_dvd.mp hmod'
  have hBn : B < n := by
    by_contra! h
    have he := Nat.mul_le_mul_left d h
    omega
  have hprime : (p:ℤ) = (d:ℤ)*n-z := by
    have hh : (p:ℤ)+(z:ℤ) = (d:ℤ)*(n:ℤ) := by exact_mod_cast hn
    omega
  refine ⟨n,hBn,?_⟩
  intro ν hν δ hδ hscale
  exact no_interior_with_prime_scaled_shift hd hp hpd (hν.symm ▸ hprime) hδ hscale

end PrimeShiftObstruction

section CovarianceSize

open scoped FinsetFamily

private theorem origin_mem_of_ne_bot {μ : YoungDiagram} (h : μ ≠ ⊥) : (0,0) ∈ μ :=
  YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero fun he => h (mixedMoment_bot_of_rowLen_zero he))

/-- Association of the two arm lengths also holds after removing the empty
subdiagram, which gives an extra mixed moment in the lower bound. -/
theorem count_add_mixed_moment_le_covariance (δ : YoungDiagram) :
    (subdiagramCount δ : ℤ) + rowColumnMoment δ ≤ rowColumnCovarianceNumerator δ := by
  classical
  let F := subdiagramFinset δ
  let s := F.erase ⊥
  have hsinf : s ⊼ s ⊆ s := by
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_infs.mp ha
    obtain ⟨hbn,hbm⟩ := Finset.mem_erase.mp hb
    obtain ⟨hcn,_⟩ := Finset.mem_erase.mp hc
    refine Finset.mem_erase.mpr ⟨?_, mem_subdiagramFinset.mpr (inf_le_left.trans (mem_subdiagramFinset.mp hbm))⟩
    intro he
    have hor : (0,0) ∈ b ⊓ c := YoungDiagram.mem_inf.mpr
      ⟨origin_mem_of_ne_bot hbn, origin_mem_of_ne_bot hcn⟩
    exact YoungDiagram.notMem_bot _ (he ▸ hor)
  have hssup : s ⊻ s ⊆ s := by
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_sups.mp ha
    obtain ⟨hbn,hbm⟩ := Finset.mem_erase.mp hb
    obtain ⟨_,hcm⟩ := Finset.mem_erase.mp hc
    refine Finset.mem_erase.mpr ⟨?_, mem_subdiagramFinset.mpr
      (sup_le (mem_subdiagramFinset.mp hbm) (mem_subdiagramFinset.mp hcm))⟩
    intro he
    have hor : (0,0) ∈ b ⊔ c := YoungDiagram.mem_sup.mpr (Or.inl (origin_mem_of_ne_bot hbn))
    exact YoungDiagram.notMem_bot _ (he ▸ hor)
  have hf (a b : YoungDiagram) : a.rowLen 0 * b.colLen 0 ≤ (1:ℕ) *
      ((a ⊔ b).rowLen 0 * (a ⊔ b).colLen 0) := by
    rw [one_mul]
    apply Nat.mul_le_mul (rowLen_mono le_sup_left 0)
    simp only [← YoungDiagram.rowLen_transpose]
    exact rowLen_mono (YoungDiagram.transposeOrderIso.monotone le_sup_right) 0
  have hh := four_functions_theorem (fun (a : YoungDiagram) => a.rowLen 0) (fun a => a.colLen 0)
    (1 : YoungDiagram → ℕ) (fun a => a.rowLen 0 * a.colLen 0)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) zero_le_one (fun _ => Nat.zero_le _)
    (by simpa only [Pi.one_apply] using hf) s s
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  have hbot : ⊥ ∈ F := mem_subdiagramFinset.mpr bot_le
  have hbotCol : (⊥ : YoungDiagram).colLen 0 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    exact YoungDiagram.notMem_bot (0,0) (YoungDiagram.mem_iff_lt_colLen.mpr h)
  have hsum (f : YoungDiagram → ℕ) (h : f ⊥ = 0) : ∑ a ∈ s, f a = ∑ a ∈ F, f a := by
    have he := Finset.sum_erase_add F f hbot
    simpa only [h,add_zero] using he
  have hR : ∑ a ∈ s, a.rowLen 0 = firstRowSum δ := hsum _ rowLen_bot
  have hC : ∑ a ∈ s, a.colLen 0 = firstRowSum δ.transpose := by
    rw [firstRowSum_transpose]
    exact hsum _ hbotCol
  have hM : ∑ a ∈ s, a.rowLen 0 * a.colLen 0 = rowColumnMoment δ := hsum _ (by simp)
  have hK : firstRowSum δ * firstRowSum δ.transpose ≤ s.card * rowColumnMoment δ := by
    rw [← hR, ← hC, ← hM]
    exact hh.trans (Nat.mul_le_mul (Finset.card_le_card hsinf) (Finset.sum_le_sum_of_subset hssup))
  have hcard : s.card+1 = subdiagramCount δ :=
    (Finset.card_erase_add_one hbot).trans (card_subdiagramFinset δ)
  have hKZ : (firstRowSum δ : ℤ) * firstRowSum δ.transpose ≤
      (s.card : ℤ) * rowColumnMoment δ := by exact_mod_cast hK
  have hcardZ : (s.card : ℤ)+1 = subdiagramCount δ := by exact_mod_cast hcard
  unfold rowColumnCovarianceNumerator
  nlinarith only [hKZ, congrArg (fun x : ℤ => x * rowColumnMoment δ) hcardZ]

private theorem width_mul_count_le_twice_firstRowSum (δ : YoungDiagram) :
    δ.rowLen 0 * subdiagramCount δ ≤ 2 * firstRowSum δ := by
  let w := δ.rowLen 0
  let σ := rectangle w 1
  have hle : σ ≤ δ := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_replicated_rows.mp h
    have hi' : i = 0 := by omega
    exact hi' ▸ YoungDiagram.mem_iff_lt_rowLen.mpr (show j < δ.rowLen 0 from hj)
  have hσ : 2 * firstRowSum σ = w * subdiagramCount σ := by
    have hr := rectangle_row_moments 1 w
    change subdiagramCount σ = (w+1).choose 1 ∧ firstRowSum σ = 1*(w+1).choose (1+1) at hr
    rw [hr.1, hr.2, one_mul, mul_comm 2]
    have he := Nat.choose_succ_right_eq (w+1) 1
    simpa only [Nat.add_sub_cancel, mul_comm] using he
  have h := firstRowSum_mul_count_le hle
  apply Nat.le_of_mul_le_mul_left _ (count_pos σ)
  calc
    subdiagramCount σ * (w * subdiagramCount δ) = (2 * firstRowSum σ) * subdiagramCount δ := by
      rw [hσ]
      ring
    _ ≤ subdiagramCount σ * (2 * firstRowSum δ) := by
      rw [mul_assoc, mul_left_comm (subdiagramCount σ) 2]
      exact Nat.mul_le_mul_left 2 h

/-- The normalized covariance shift grows at least as one plus a quarter of the
product of the interior width and height. -/
theorem covariance_ge_dimensions (δ : YoungDiagram) :
    (4 + (δ.rowLen 0 : ℤ) * δ.colLen 0) * subdiagramCount δ ≤
      4 * rowColumnCovarianceNumerator δ := by
  let w := subdiagramCount δ
  let r := δ.rowLen 0
  let c := δ.colLen 0
  let S := firstRowSum δ
  let T := firstRowSum δ.transpose
  let M := rowColumnMoment δ
  have hr : r*w ≤ 2*S := width_mul_count_le_twice_firstRowSum δ
  have hc : c*w ≤ 2*T := by
    simpa only [YoungDiagram.rowLen_transpose, subdiagramCount_transpose] using
      width_mul_count_le_twice_firstRowSum δ.transpose
  have hK := count_add_mixed_moment_le_covariance δ
  have hF : (S:ℤ)*T ≤ (w:ℤ)*M := by
    have h := count_le_rowColumnCovarianceNumerator δ
    unfold rowColumnCovarianceNumerator at h
    change (w:ℤ) ≤ (w:ℤ)*((M:ℤ)+1) - (S:ℤ)*T at h
    nlinarith only [h]
  have hbound : r*c*w ≤ 4*M := by
    have hchain : w*(r*c*w) ≤ w*(4*M) := by
      calc
        w*(r*c*w) = (r*w)*(c*w) := by ring
        _ ≤ (2*S)*(2*T) := Nat.mul_le_mul hr hc
        _ = 4*(S*T) := by ring
        _ ≤ 4*(w*M) := Nat.mul_le_mul_left 4 (by exact_mod_cast hF)
        _ = w*(4*M) := by ring
    exact Nat.le_of_mul_le_mul_left hchain (count_pos δ)
  have hboundZ : (r:ℤ)*c*w ≤ 4*(M:ℤ) := by exact_mod_cast hbound
  change (4+(r:ℤ)*c)*(w:ℤ) ≤ _
  change (w:ℤ)+(M:ℤ) ≤ _ at hK
  nlinarith only [hboundZ, hK]

/-- Bounded normalized covariance shifts occur for only finitely many interiors. -/
theorem finite_interiors_of_bounded_covariance_shift (B : ℕ) :
    {δ : YoungDiagram | rowColumnCovarianceNumerator δ ≤ (B:ℤ)*subdiagramCount δ}.Finite := by
  apply (subdiagrams_finite (rectangle (4*B) (4*B))).subset
  intro δ hb
  change rowColumnCovarianceNumerator δ ≤ (B:ℤ)*subdiagramCount δ at hb
  have hprodZ : (δ.rowLen 0:ℤ)*δ.colLen 0 ≤ 4*(B:ℤ) := by
    have hw : 0 < (subdiagramCount δ:ℤ) := by exact_mod_cast count_pos δ
    apply (mul_le_mul_iff_left₀ hw).mp
    have h := covariance_ge_dimensions δ
    nlinarith only [h,hb,hw]
  have hprod : δ.rowLen 0*δ.colLen 0 ≤ 4*B := by exact_mod_cast hprodZ
  rintro ⟨i,j⟩ hj
  have hi0 : i < δ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp (δ.up_left_mem le_rfl (Nat.zero_le _) hj)
  have hj0 : j < δ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp (δ.up_left_mem (Nat.zero_le _) le_rfl hj)
  exact mem_replicated_rows.mpr
    ⟨hi0.trans_le ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hj0)).trans hprod),
      hj0.trans_le ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hi0)).trans hprod)⟩

/-- A row match gives a divisibility condition involving only the diagram
obtained by removing its first column. -/
theorem tail_period_dvd_covariance_discrepancy {τ : YoungDiagram} {n : ℕ}
    (h : tailMatches τ n) :
    (subdiagramCount τ : ℤ) ∣ (subdiagramCount (dropFirstCol τ) : ℤ)*n -
      rowColumnCovarianceNumerator (dropFirstCol τ).transpose := by
  let μ := prependRow (tailWidth τ) τ (tailWidth_le τ)
  have hpos : 0 < μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (mem_prependRow_zero.mpr
      ((by omega : 0 < τ.colLen 0+2).trans_le (le_max_right _ _)))
  have hC := arm_shift_eq_interior_covariance μ hpos
  dsimp only at hC
  rw [show dropFirstRow μ = τ from dropFirstRow_prependRow _ _] at hC
  change (subdiagramCount (dropFirstCol τ):ℤ)*(tailBase τ:ℤ) -
    (subdiagramCount τ:ℤ)*subdiagramCount (dropFirstCol μ) = _ at hC
  have hmod : (tailBase τ : ℤ) ≡ n [ZMOD (subdiagramCount τ : ℤ)] :=
    Int.natCast_modEq_iff.mpr h
  obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp hmod
  refine ⟨(subdiagramCount (dropFirstCol τ):ℤ)*s + subdiagramCount (dropFirstCol μ), ?_⟩
  linear_combination (subdiagramCount (dropFirstCol τ):ℤ)*hs + hC

/-- Simultaneous matches constrain the two covariance shifts modulo the
common part of their periods. -/
theorem gcd_tail_periods_dvd_covariance_difference {τ σ : YoungDiagram} {n : ℕ}
    (hτ : tailMatches τ n) (hσ : tailMatches σ n) :
    let u := subdiagramCount (dropFirstCol τ)
    let v := subdiagramCount (dropFirstCol σ)
    let x := rowColumnCovarianceNumerator (dropFirstCol τ).transpose
    let y := rowColumnCovarianceNumerator (dropFirstCol σ).transpose
    ((subdiagramCount τ).gcd (subdiagramCount σ) : ℤ) ∣ (v:ℤ)*x - (u:ℤ)*y := by
  intro u v x y
  let g := (subdiagramCount τ).gcd (subdiagramCount σ)
  have hleft : (g:ℤ) ∣ (u:ℤ)*n-x :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans
      (tail_period_dvd_covariance_discrepancy hτ)
  have hright : (g:ℤ) ∣ (v:ℤ)*n-y :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans
      (tail_period_dvd_covariance_discrepancy hσ)
  have he : (u:ℤ)*((v:ℤ)*n-y)-(v:ℤ)*((u:ℤ)*n-x) = (v:ℤ)*x-(u:ℤ)*y := by ring
  exact he ▸ dvd_sub (hright.mul_left (u:ℤ)) (hleft.mul_left (v:ℤ))

/-- For two fixed interiors with different covariance shifts, the common part
of the periods of any matching tails is bounded. -/
theorem covariance_shifts_equal_of_large_common_tail_period {τ σ : YoungDiagram} {n : ℕ}
    (hτ : tailMatches τ n) (hσ : tailMatches σ n) :
    let u := subdiagramCount (dropFirstCol τ)
    let v := subdiagramCount (dropFirstCol σ)
    let x := rowColumnCovarianceNumerator (dropFirstCol τ).transpose
    let y := rowColumnCovarianceNumerator (dropFirstCol σ).transpose
    ((v:ℤ)*x - (u:ℤ)*y).natAbs < (subdiagramCount τ).gcd (subdiagramCount σ) →
      (v:ℤ)*x = (u:ℤ)*y := by
  intro u v x y hlarge
  have hd := gcd_tail_periods_dvd_covariance_difference hτ hσ
  have hdN : (subdiagramCount τ).gcd (subdiagramCount σ) ∣ ((v:ℤ)*x-(u:ℤ)*y).natAbs := by
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  have hzero : ((v:ℤ)*x-(u:ℤ)*y).natAbs = 0 :=
    Nat.eq_zero_of_not_pos (fun hpos => (not_le_of_gt hlarge) (Nat.le_of_dvd hpos hdN))
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)

/-- At an integer greater than the shift bound, only finitely many row tails
with bounded normalized covariance can match its residue. -/
theorem finite_tail_matches_of_bounded_covariance {B n : ℕ} (hn : B < n) :
    {τ : YoungDiagram | rowColumnCovarianceNumerator (dropFirstCol τ).transpose ≤
      (B:ℤ)*subdiagramCount (dropFirstCol τ) ∧ tailMatches τ n}.Finite := by
  let S : Set YoungDiagram := {δ | rowColumnCovarianceNumerator δ ≤ (B:ℤ)*subdiagramCount δ}
  have hS : S.Finite := finite_interiors_of_bounded_covariance_shift B
  obtain ⟨W,hW⟩ := (hS.image subdiagramCount).bddAbove
  apply (Set.Finite.biUnion (Finset.range (W*n+1)).finite_toSet
    (fun m _ => subdiagramCount_fiber_finite m)).subset
  rintro τ ⟨hshift, hmatch⟩
  let δ := (dropFirstCol τ).transpose
  let w := subdiagramCount (dropFirstCol τ)
  let K := rowColumnCovarianceNumerator δ
  have hmem : δ ∈ S := by
    change K ≤ (B:ℤ)*subdiagramCount (dropFirstCol τ).transpose
    simpa only [subdiagramCount_transpose] using hshift
  have hw : 0 < (w:ℤ) := by exact_mod_cast count_pos (dropFirstCol τ)
  have hwW : (w:ℤ) ≤ W := by
    exact_mod_cast (subdiagramCount_transpose (dropFirstCol τ)).symm.le.trans
      (hW (Set.mem_image_of_mem _ hmem))
  have hK : 0 ≤ K := by
    have h := count_le_rowColumnCovarianceNumerator (dropFirstCol τ).transpose
    rw [subdiagramCount_transpose] at h
    exact hw.le.trans h
  have hdiff : 0 < (w:ℤ)*n-K := sub_pos.mpr (calc
    K ≤ (B:ℤ)*w := hshift
    _ < (n:ℤ)*w := mul_lt_mul_of_pos_right (by exact_mod_cast hn) hw
    _ = (w:ℤ)*n := mul_comm _ _)
  have hper : (subdiagramCount τ:ℤ) ≤ (w:ℤ)*n-K :=
    Int.le_of_dvd hdiff (tail_period_dvd_covariance_discrepancy hmatch)
  have hle : subdiagramCount τ ≤ W*n := by
    exact_mod_cast hper.trans ((sub_le_self _ hK).trans (mul_le_mul_of_nonneg_right hwW (by positivity)))
  exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩

end CovarianceSize

section ClippedExactRefinements

private theorem prime_dvd_height_of_clipped_row_coefficients (w h p : ℕ) (hw : 0 < w) (hh : 0 < h)
    (hu : p ∣ subdiagramCount (dropFirstRow (clippedRectangle w h)))
    (hz : p ∣ subdiagramCount (dropFirstCol (dropFirstRow (clippedRectangle w h)))) : p ∣ h := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [dropFirstRow_clippedRectangle] at hu
  rw [dropFirstRow_clippedRectangle, dropFirstCol_clippedRectangle] at hz
  have hU := clippedRectangle_count_add_one (w+1) h
  have hZ := clippedRectangle_count_add_one w h
  rw [rectangle_count] at hU hZ
  have he := rectangle_count_choose_succ_width (w+1) (h+1)
  rw [← hU, ← hZ] at he
  have hlin : (w+1+1)*subdiagramCount (clippedRectangle (w+1) h) =
      (w+1+(h+1)+1)*subdiagramCount (clippedRectangle w h) + (h+1) := by
    nlinarith only [he]
  have hd : p ∣ (w+1+(h+1)+1)*subdiagramCount (clippedRectangle w h) + (h+1) :=
    hlin ▸ (dvd_mul_of_dvd_right hu _)
  have hd' := Nat.dvd_sub hd (dvd_mul_of_dvd_right hz (w+1+(h+1)+1))
  simpa only [Nat.add_sub_cancel_left] using hd'

private theorem exists_coprime_affine_value (u z m : ℕ) (hm : 0 < m)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ u → ¬ p ∣ z) :
    ∃ b : ℕ, (u+b*z).Coprime m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0, by simp⟩
  | prime_pow p e hp he =>
    by_cases hu : p ∣ u
    · have hz := hlocal p hp (dvd_pow_self _ (by omega)) hu
      have hsum : ¬ p ∣ u+z := fun h => hz (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h hu)
      exact ⟨1, by simpa only [one_mul] using (hp.coprime_iff_not_dvd.mpr hsum).symm.pow_right e⟩
    · exact ⟨0, by simpa only [zero_mul,add_zero] using (hp.coprime_iff_not_dvd.mpr hu).symm.pow_right e⟩
  | coprime s t hs ht hst ihs iht =>
    obtain ⟨bₛ,hₛ⟩ := ihs (by omega) (fun p hp hps => hlocal p hp (hps.trans (dvd_mul_right s t)))
    obtain ⟨bₜ,hₜ⟩ := iht (by omega) (fun p hp hpt => hlocal p hp (hpt.trans (dvd_mul_left t s)))
    let b := Nat.chineseRemainder hst bₛ bₜ
    refine ⟨b.val,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩⟩
    · have he := ((b.property.1.mul_right z).add_left u).gcd_eq
      change Nat.gcd (u+b.val*z) s = 1
      exact he.trans hₛ.gcd_eq_one
    · have he := ((b.property.2.mul_right z).add_left u).gcd_eq
      change Nat.gcd (u+b.val*z) t = 1
      exact he.trans hₜ.gcd_eq_one

private theorem exists_clipped_row_period_coprime (w h m : ℕ) (hw : 0 < w) (hh : 0 < h)
    (hm : 0 < m) (hc : h.Coprime m) :
    ∃ b : ℕ, (subdiagramCount (dropFirstRow (extendCol (clippedRectangle w h) b))).Coprime m := by
  let μ := clippedRectangle w h
  obtain ⟨b,hb⟩ := exists_coprime_affine_value (subdiagramCount (dropFirstRow μ))
    (subdiagramCount (dropFirstCol (dropFirstRow μ))) m hm (by
      intro p hp hm hu hz
      have hh' := prime_dvd_height_of_clipped_row_coefficients w h p hw hh hu hz
      exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hh' hm))
  refine ⟨b,?_⟩
  rw [dropFirstRow_extendCol (clippedRectangle_pos w h hw), subdiagramCount_extendCol]
  exact hb

private theorem exists_clipped_refinement (w H m r k : ℕ) (hw : 2 ≤ w) (hm : 0 < m) :
    ∃ M e N : ℕ, ∃ S : Finset ℕ, 0 < M ∧ m ∣ M ∧ e ≡ r [MOD m] ∧ S.card = k ∧
      (∀ h ∈ S, 2 ≤ h ∧ H ≤ h) ∧ ∀ n : ℕ, N ≤ n → n ≡ e [MOD M] →
        ∀ h ∈ S, ∃ a b : ℕ, subdiagramCount (extendRow (extendCol (clippedRectangle w h) b) a) = n := by
  induction k with
  | zero => exact ⟨m,r,0,∅,hm,dvd_rfl,Nat.ModEq.refl _,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨M,e,N,S,hM,hmM,he,hS,hheight,hcount⟩ := ih
    let B := max H (S.sup id)+2
    let h := M*B+1
    have hB : B ≤ h := (Nat.le_mul_of_pos_left B hM).trans (Nat.le_add_right _ _)
    have h₂ : 2 ≤ h := by dsimp only [B] at hB; omega
    have hH : H ≤ h := ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans hB
    have hSmax : S.sup id < h := by dsimp only [B] at hB; omega
    have hnot : h ∉ S := fun hmem => (not_le_of_gt hSmax) (Finset.le_sup (f := id) hmem)
    have hcop : h.Coprime M := by
      dsimp only [h]
      rw [add_comm, Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left M
    obtain ⟨b,hb⟩ := exists_clipped_row_period_coprime w h M (by omega) (by omega) hM hcop
    let μ := extendCol (clippedRectangle w h) b
    let q := subdiagramCount (dropFirstRow μ)
    let c := subdiagramCount μ
    let C := Nat.chineseRemainder hb.symm e c
    have hMq := dvd_mul_right M q
    refine ⟨M*q,C.val,max N c,insert h S,Nat.mul_pos hM (count_pos _),hmM.trans hMq,
      (C.property.1.of_dvd hmM).trans he,by rw [Finset.card_insert_of_notMem hnot,hS], ?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨h₂,hH⟩
      · exact hheight _ hj
    · intro n hn hmod j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hbase : c ≤ n := (le_max_right _ _).trans hn
        have hres := (hmod.of_dvd (dvd_mul_left q M)).trans C.property.2
        obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hbase).mp hres.symm
        refine ⟨a,b,?_⟩
        change subdiagramCount (extendRow μ a) = n
        rw [subdiagramCount_extendRow]
        change c+a*q = n
        rw [mul_comm a q, ← ha, Nat.add_sub_of_le hbase]
      · exact hcount n ((le_max_left _ _).trans hn) ((hmod.of_dvd hMq).trans C.property.1) j hj

private theorem colLen_clippedRectangle (w h : ℕ) (hw : 0 < w) : (clippedRectangle w h).colLen 0 = h+1 := by
  apply eq_of_lt_iff_lt
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen,mem_clippedRectangle]
  refine ⟨fun h => h.2.1, fun hi => ⟨?_,hi,Nat.zero_lt_succ _⟩⟩
  exact fun he => hw.ne' (congrArg Prod.snd he).symm

private theorem clipped_arm_interior_eq (w h a b : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    dropFirstCol (dropFirstRow (extendRow (extendCol (clippedRectangle w h) b) a)) =
      clippedRectangle (w-1) (h-1) := by
  rw [dropFirstCol_dropFirstRow_extend_arms _ (clippedRectangle_pos w h (by omega))]
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [dropFirstRow_clippedRectangle,dropFirstCol_clippedRectangle, Nat.succ_sub_one, Nat.succ_sub_one]

/-- Every congruence class contains a finer class on which arbitrarily many
clipped interiors above a prescribed height contribute exact representations. -/
theorem exists_class_with_many_clipped_interiors (w H m r k : ℕ) (hw : 2 ≤ w) (hm : 0 < m) :
    ∃ M e N : ℕ, 0 < M ∧ m ∣ M ∧ e ≡ r [MOD m] ∧
      ∀ n : ℕ, N ≤ n → n ≡ e [MOD M] →
        k ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n ∧
          ∃ h : ℕ, H ≤ h ∧ dropFirstCol (dropFirstRow ν) = clippedRectangle (w-1) (h-1)} := by
  obtain ⟨M,e,N,S,hM,hmM,he,hS,hheight,hcount⟩ := exists_clipped_refinement w H m r k hw hm
  refine ⟨M,e,N,hM,hmM,he,?_⟩
  intro n hn hmod
  have hcount' (h : ℕ) (hs : h ∈ S) := hcount n hn hmod h hs
  choose a b hab using hcount'
  let D : Set YoungDiagram := {ν | subdiagramCount ν = n ∧
    ∃ h : ℕ, H ≤ h ∧ dropFirstCol (dropFirstRow ν) = clippedRectangle (w-1) (h-1)}
  let : Finite D := ((subdiagramCount_fiber_finite n).subset fun _ h => h.1).to_subtype
  let f (h : (S : Set ℕ)) : D := ⟨extendRow (extendCol (clippedRectangle w h.val) (b h.val h.property))
    (a h.val h.property), hab h.val h.property, h.val, (hheight _ h.property).2,
      clipped_arm_interior_eq _ _ _ _ hw (hheight _ h.property).1⟩
  have hcol (h : (S : Set ℕ)) : (dropFirstCol (dropFirstRow (f h).val)).colLen 0 = h.val := by
    change (dropFirstCol (dropFirstRow (extendRow (extendCol (clippedRectangle w h.val) _) _))).colLen 0 = _
    rw [clipped_arm_interior_eq _ _ _ _ hw (hheight _ h.property).1, colLen_clippedRectangle _ _ (by omega)]
    exact Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans (hheight _ h.property).1)
  have hinj : Function.Injective f := by
    intro h j he
    have hc := congrArg (fun ν : D => (dropFirstCol (dropFirstRow ν.val)).colLen 0) he
    change (dropFirstCol (dropFirstRow (f h).val)).colLen 0 =
      (dropFirstCol (dropFirstRow (f j).val)).colLen 0 at hc
    rw [hcol h,hcol j] at hc
    exact Subtype.ext hc
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hS, Nat.card_coe_set_eq] at hle
  exact hle

end ClippedExactRefinements

section ClippedNegativePeriods

private theorem rectangular_binomial_ge_quadratic (w h : ℕ) (hh : 2 ≤ h) :
    (w+2)*(w+1) ≤ 2*(w+h).choose h := by
  have hchoose : (w+2).choose 2 ≤ (w+h).choose h := by
    rw [← Nat.choose_symm_add (a := w) (b := 2), ← Nat.choose_symm_add (a := w) (b := h)]
    exact Nat.choose_le_choose w (Nat.add_le_add_left hh w)
  have he := Nat.choose_succ_right_eq (w+2) 1
  rw [Nat.choose_one_right, show w+2-1=w+1 by omega, mul_comm _ 2] at he
  rw [← he]
  exact Nat.mul_le_mul_left 2 hchoose

/-- A clipped core with both interior dimensions at least two can extend along a
row progression matching a fixed negative integer only at bounded dimensions
and bounded first-column extension. -/
theorem clipped_negative_period_bounds {w h b k : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h) :
    let μ := extendCol (clippedRectangle w h) b
    subdiagramCount (dropFirstRow μ) ∣ subdiagramCount μ + k →
    w ≤ 2*(k+2) ∧ h ≤ 2*(k+2) ∧ b ≤ w+1+(h+1)*k := by
  intro μ hdiv
  let q := subdiagramCount (dropFirstRow μ)
  let c := subdiagramCount μ
  let s := w+h+1
  let W := (w+h).choose h
  let U := (w+1+h).choose h
  let V := (w+(h+1)).choose (h+1)
  let C := (w+1+(h+1)).choose (h+1)
  let D := w+1+(h+1)*k
  let E := U+w*(b+1)+(h+1)*k
  have hqpos : 0 < q := count_pos _
  have hq : q+(b+1)=U+b*W := by
    have he (x y : ℕ) := clippedRectangle_count_add_one x y
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    change subdiagramCount (dropFirstRow (extendCol (clippedRectangle (w+1) (h+1)) b))+(b+1) = _
    rw [dropFirstRow_extendCol (clippedRectangle_pos _ _ (Nat.zero_lt_succ _)),
      dropFirstRow_clippedRectangle, subdiagramCount_extendCol, dropFirstCol_clippedRectangle]
    have hU := he (w+1) h
    have hW := he w h
    rw [rectangle_count] at hU hW
    change _ = (w+1+1+(h+1)).choose (h+1)+b*(w+1+(h+1)).choose (h+1)
    rw [← hU, ← hW]
    ring
  have hc : c+(b+1)=C+b*V := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    change subdiagramCount (extendCol (clippedRectangle (w+1) h) b)+(b+1) = _
    rw [subdiagramCount_extendCol,dropFirstCol_clippedRectangle]
    have hC := clippedRectangle_count_add_one (w+1) h
    have hV := clippedRectangle_count_add_one w h
    rw [rectangle_count] at hC hV
    change _ = (w+1+1+(h+1)).choose (h+1)+b*(w+1+(h+1)).choose (h+1)
    rw [← hC, ← hV]
    ring
  have hLC : (h+1)*C = (s+1)*U := by
    dsimp only [C,s,U]
    rw [rectangle_count_choose_succ_height (w+1) h]
    rw [show w+1+h+1 = w+h+1+1 by omega]
  have hLV : (h+1)*V = s*W := rectangle_count_choose_succ_height w h
  have hlin : (h+1)*(c+k)=s*q+E := by
    change (h+1)*(c+k) = s*q+(U+w*(b+1)+(h+1)*k)
    have h := congrArg ((h+1)*·) hc
    have h' := congrArg (s*·) hq
    have hv := congrArg (b*·) hLV
    dsimp only [s] at hLC h' hv ⊢
    nlinarith only [h,h',hv,hLC]
  have hdE : q ∣ E := by
    have h : q ∣ (h+1)*(c+k) := dvd_mul_of_dvd_right hdiv _
    rw [hlin] at h
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h (dvd_mul_left q s)
  have hquadw : (w+2)*(w+1) ≤ 2*W := rectangular_binomial_ge_quadratic w h hh
  have hquadh : (h+2)*(h+1) ≤ 2*W := by
    change (h+2)*(h+1) ≤ 2*(w+h).choose h
    rw [← Nat.choose_symm_add (a := w) (b := h)]
    simpa only [add_comm h w] using rectangular_binomial_ge_quadratic h w hw
  have hW : w+1 < W := by
    have he : 0 < w*(w+1) := Nat.mul_pos (by omega) (Nat.zero_lt_succ _)
    nlinarith only [hquadw,he]
  have hWU : W ≤ U := Nat.choose_le_choose h (by omega)
  have hUE : U ≤ E := by dsimp only [E]; omega
  have hEpos : 0 < E := (Nat.zero_lt_succ w).trans (hW.trans_le (hWU.trans hUE))
  have hqE : q+(w+1)*b+D=E+W*b := by
    dsimp only [D,E]
    nlinarith only [hq]
  have hbBound : b ≤ D := by
    by_contra! hb
    have ht := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hW)
    have hlt : E < q := by nlinarith only [hqE, ht, hb]
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hEpos hdE)
  have hsmall : W ≤ 2*(w+1)+(h+1)*k := by
    by_contra! hlarge
    by_cases hb : b=0
    · have hgt : q < E := by dsimp only [E]; rw [hb] at hq ⊢; omega
      have hlo : E < q+q := by dsimp only [E]; rw [hb] at hq ⊢; omega
      have hrem : q ∣ E-q := Nat.dvd_sub hdE dvd_rfl
      have hbnd := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hrem
      omega
    · have hbp : 0 < b := Nat.pos_of_ne_zero hb
      have hDb : D ≤ D*b := Nat.le_mul_of_pos_right _ hbp
      have ht : ((w+1)+D)*b < W*b := Nat.mul_lt_mul_of_pos_right (by dsimp [D]; omega) hbp
      have hlt : E < q := by nlinarith only [hqE,hDb,ht]
      exact (not_le_of_gt hlt) (Nat.le_of_dvd hEpos hdE)
  have hmax : max w h ≤ 2*(k+2) := by
    let j := max w h
    have hquad : (j+2)*(j+1) ≤ 2*W := by
      rcases le_total w h with hle | hle
      · simpa only [j,max_eq_right hle] using hquadh
      · simpa only [j,max_eq_left hle] using hquadw
    have hlinear : W ≤ (k+2)*(j+1) := hsmall.trans (by
      calc
        2*(w+1)+(h+1)*k ≤ 2*(j+1)+(j+1)*k := Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_left w h) _))
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_right w h) _))
        _ = (k+2)*(j+1) := by ring)
    have hcmp : (j+2)*(j+1) ≤ (2*(k+2))*(j+1) := hquad.trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hlinear)
    exact (Nat.le_of_mul_le_mul_right hcmp (Nat.zero_lt_succ _)).trans' (by omega)
  exact ⟨(le_max_left w h).trans hmax,(le_max_right w h).trans hmax,hbBound⟩

/-- Only finitely many clipped interiors of both dimensions at least two give
full-period row matches to a fixed negative integer. -/
theorem finite_clipped_negative_period_parameters (k : ℕ) :
    {p : (ℕ × ℕ) × ℕ | 2 ≤ p.1.1 ∧ 2 ≤ p.1.2 ∧
      let μ := extendCol (clippedRectangle p.1.1 p.1.2) p.2
      subdiagramCount (dropFirstRow μ) ∣ subdiagramCount μ + k}.Finite := by
  let B := 2*(k+2)
  let F := ((Finset.range (B+1)) ×ˢ (Finset.range (B+1))) ×ˢ
    (Finset.range ((B+1)*(k+1)+1))
  apply F.finite_toSet.subset
  rintro ⟨⟨w,h⟩,b⟩ ⟨hw,hh,hd⟩
  obtain ⟨hwB,hhB,hb⟩ := clipped_negative_period_bounds hw hh hd
  have hbB : b ≤ (B+1)*(k+1) := by
    calc
      b ≤ w+1+(h+1)*k := hb
      _ ≤ B+1+(B+1)*k := Nat.add_le_add (Nat.add_le_add_right hwB _)
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hhB _))
      _ = (B+1)*(k+1) := by ring
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hwB), Finset.mem_range.mpr (Nat.lt_succ_of_le hhB)⟩,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hbB)⟩

private theorem count_modEq_dropFirstRow_tailBase (μ : YoungDiagram) :
    subdiagramCount μ ≡ tailBase (dropFirstRow μ) [MOD subdiagramCount (dropFirstRow μ)] := by
  let τ := dropFirstRow μ
  let q := subdiagramCount τ
  have hbase : tailBase τ + firstRowSum τ = (tailWidth τ+1)*q :=
    subdiagramCount_prependRow_add_firstRowSum τ (tailWidth_le τ)
  have hcount : subdiagramCount μ+firstRowSum τ = (μ.rowLen 0+1)*q := by
    have h := subdiagramCount_prependRow_add_firstRowSum (dropFirstRow μ) (dropFirstRow_fits μ)
    rw [prepend_dropFirstRow rfl (dropFirstRow_fits μ)] at h
    exact h
  change subdiagramCount μ ≡ tailBase τ [MOD q]
  apply Nat.ModEq.add_right_cancel' (firstRowSum τ)
  rw [hcount,hbase]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm

/-- The clipped family supplies only finitely many distinct complete tail
matches to a negative integer profile, even with unbounded dimensions. -/
theorem finite_clipped_tails_matching_negative (k : ℕ) :
    {τ : YoungDiagram | (∃ w h b : ℕ, 2 ≤ w ∧ 2 ≤ h ∧
      τ = dropFirstRow (extendCol (clippedRectangle w h) b)) ∧
      profileMatches (integerResidueProfile (-(k:ℤ))) τ}.Finite := by
  let f (p : (ℕ × ℕ) × ℕ) := dropFirstRow (extendCol (clippedRectangle p.1.1 p.1.2) p.2)
  apply ((finite_clipped_negative_period_parameters k).image f).subset
  rintro τ ⟨⟨w,h,b,hw,hh,rfl⟩,hm⟩
  let μ := extendCol (clippedRectangle w h) b
  let τ := dropFirstRow μ
  let q := subdiagramCount τ
  change profileMatches (integerResidueProfile (-(k:ℤ))) τ at hm
  have hmod := count_modEq_dropFirstRow_tailBase μ
  have hmodZ := (Int.natCast_modEq_iff.mpr hmod).trans ((profileMatches_integer_iff _ _).mp hm)
  have hd : q ∣ subdiagramCount μ+k := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_add,Nat.cast_zero,neg_add_cancel] using hmodZ.add_right (k:ℤ)
  exact ⟨((w,h),b),⟨hw,hh,hd⟩,rfl⟩

end ClippedNegativePeriods

section ColumnNotches

/-- A rectangle of width `w+1` and height `h+t+1` with the final column
removed from its bottom `t+1` rows. -/
def columnNotch (w h t : ℕ) : YoungDiagram where
  cells := (rectangle (w+1) (h+t+1)).cells.filter fun p => p.1 < h ∨ p.2 < w
  isLowerSet := by
    intro y x hxy hy
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hy ⊢
    exact ⟨(rectangle (w+1) (h+t+1)).isLowerSet hxy hy.1,
      hy.2.imp (fun hi => hxy.1.trans_lt hi) (fun hj => hxy.2.trans_lt hj)⟩

private theorem mem_notch_rectangle {w h i j : ℕ} :
    (i,j) ∈ rectangle w h ↔ i < h ∧ j < w := mem_replicated_rows

private theorem mem_columnNotch {w h t i j : ℕ} :
    (i,j) ∈ columnNotch w h t ↔ i < h+t+1 ∧ j < w+1 ∧ (i < h ∨ j < w) := by
  change (i,j) ∈ (rectangle (w+1) (h+t+1)).cells.filter _ ↔ _
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_notch_rectangle, and_assoc]

private theorem columnNotch_width_le (w h t : ℕ) : (columnNotch w h t).rowLen 0 ≤ w+1 := by
  apply Nat.le_of_not_gt
  intro he
  have hm : (0,w+1) ∈ columnNotch w h t := YoungDiagram.mem_iff_lt_rowLen.mpr he
  exact (lt_irrefl _) (mem_columnNotch.mp hm).2.1

private theorem columnNotch_eq_prepend (w h t : ℕ) :
    columnNotch w (h+1) t = prependRow (w+1) (columnNotch w h t) (columnNotch_width_le w h t) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  cases i with
  | zero => simp [mem_columnNotch]
  | succ i =>
    simp only [mem_prependRow_succ, mem_columnNotch, Nat.add_lt_add_iff_right]
    rw [show h+1+t = h+t+1 by omega]

private theorem capWidth_columnNotch_eq_rectangle {w h t j : ℕ} (hj : j ≤ w) :
    capWidth j (columnNotch w h t) = capWidth j (rectangle (w+1) (h+t+1)) := by
  apply SetLike.ext
  rintro ⟨i,l⟩
  rw [mem_capWidth, mem_capWidth, mem_columnNotch, mem_notch_rectangle]
  constructor
  · rintro ⟨⟨hi,hl,_⟩,hj'⟩
    exact ⟨⟨hi,hl⟩,hj'⟩
  · rintro ⟨⟨hi,hl⟩,hj'⟩
    exact ⟨⟨hi,hl,Or.inr (hj'.trans_le hj)⟩,hj'⟩

/-- Removing the strip loses exactly the subdiagram count of the rectangle
below the first deleted cell. -/
theorem columnNotch_count_add_rectangle (w h t : ℕ) :
    subdiagramCount (columnNotch w h t) + subdiagramCount (rectangle (w+1) t) =
      subdiagramCount (rectangle (w+1) (h+t+1)) := by
  induction h with
  | zero =>
    have he : columnNotch w 0 t = rectangle w (t+1) := by
      apply SetLike.ext
      rintro ⟨i,j⟩
      simp only [mem_columnNotch, mem_notch_rectangle, zero_add, Nat.not_lt_zero, false_or]
      exact ⟨fun ⟨hi,_,hj⟩ => ⟨hi,hj⟩, fun ⟨hi,hj⟩ => ⟨hi,hj.trans (Nat.lt_succ_self _),hj⟩⟩
    rw [he, zero_add, rectangle_count, rectangle_count, rectangle_count]
    rw [show w+1+(t+1) = (w+t+1)+1 by omega, show w+1+t=w+t+1 by omega,
      show w+(t+1)=w+t+1 by omega, Nat.choose_succ_succ']
    exact Nat.add_comm _ _
  | succ h ih =>
    have hl : subdiagramCount (columnNotch w (h+1) t) =
        (∑ j ∈ Finset.range (w+1), subdiagramCount (capWidth j (columnNotch w h t))) +
          subdiagramCount (columnNotch w h t) := by
      rw [columnNotch_eq_prepend, subdiagramCount_prependRow_sum, Finset.sum_range_succ,
        capWidth_eq_self (columnNotch_width_le w h t)]
    have hr : subdiagramCount (rectangle (w+1) ((h+t+1)+1)) =
        (∑ j ∈ Finset.range (w+1), subdiagramCount (capWidth j (rectangle (w+1) (h+t+1)))) +
          subdiagramCount (rectangle (w+1) (h+t+1)) := by
      have hfit : (rectangle (w+1) (h+t+1)).rowLen 0 ≤ w+1 := rowLen_replicate_le _ _
      have he : rectangle (w+1) ((h+t+1)+1) = prependRow (w+1) (rectangle (w+1) (h+t+1))
          hfit := prependRow_replicate _ _
      refine (congrArg subdiagramCount he).trans ((subdiagramCount_prependRow_sum _ hfit).trans ?_)
      rw [Finset.sum_range_succ, capWidth_eq_self hfit]
    have hs : ∑ j ∈ Finset.range (w+1), subdiagramCount (capWidth j (columnNotch w h t)) =
        ∑ j ∈ Finset.range (w+1), subdiagramCount (capWidth j (rectangle (w+1) (h+t+1))) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [capWidth_columnNotch_eq_rectangle (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hl, add_assoc, ih, hs, show h.succ+t+1=(h+t+1)+1 by omega, hr]

private theorem dropFirstRow_columnNotch (w h t : ℕ) :
    dropFirstRow (columnNotch w (h+1) t) = columnNotch w h t := by
  rw [columnNotch_eq_prepend, dropFirstRow_prependRow]

private theorem dropFirstCol_columnNotch (w h t : ℕ) :
    dropFirstCol (columnNotch (w+1) h t) = columnNotch w h t := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_dropFirstCol, mem_columnNotch, Nat.add_lt_add_iff_right]

/-- The correction for a longer corner strip when both outer arms are free. -/
theorem column_notch_arm_count (w h t a b : ℕ) :
    subdiagramCount (extendRow (extendCol (columnNotch (w+1) (h+1) t) b) a) +
      (a+1)*(subdiagramCount (rectangle (w+2) t) + b*subdiagramCount (rectangle (w+1) t)) =
      subdiagramCount (extendRow (extendCol (rectangle (w+2) (h+t+2)) b) a) := by
  let μ := columnNotch (w+1) (h+1) t
  let R := rectangle (w+2) (h+t+2)
  have hμ : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (mem_columnNotch.mpr ⟨by omega,by omega,Or.inl (Nat.zero_lt_succ _)⟩)
  have hR : 0 < R.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (mem_replicated_rows.mpr ⟨by omega,by omega⟩)
  change subdiagramCount (extendRow (extendCol μ b) a) + _ = subdiagramCount (extendRow (extendCol R b) a)
  rw [subdiagramCount_extend_arms μ hμ, subdiagramCount_extend_arms R hR]
  have hμC : subdiagramCount μ + subdiagramCount (rectangle (w+2) t) = subdiagramCount R := by
    dsimp only [μ,R]
    rw [show h+t+2 = h+1+t+1 by omega]
    exact columnNotch_count_add_rectangle _ _ _
  have hμU : subdiagramCount (dropFirstRow μ) + subdiagramCount (rectangle (w+2) t) =
      subdiagramCount (dropFirstRow R) := by
    dsimp only [μ,R]
    rw [dropFirstRow_columnNotch, show h+t+2=h+t+1+1 by omega]
    change _ = subdiagramCount (dropFirstRow (fromRows (List.replicate (h+t+1+1) (w+2))))
    rw [dropFirstRow_replicate]
    exact columnNotch_count_add_rectangle _ _ _
  have hμV : subdiagramCount (dropFirstCol μ) + subdiagramCount (rectangle (w+1) t) =
      subdiagramCount (dropFirstCol R) := by
    dsimp only [μ,R]
    rw [dropFirstCol_columnNotch]
    change _ = subdiagramCount (dropFirstCol (fromRows (List.replicate (h+t+2) (w+1+1))))
    rw [dropFirstCol_replicate]
    change _ = subdiagramCount (rectangle (w+1) (h+t+2))
    rw [show h+t+2=h+1+t+1 by omega]
    exact columnNotch_count_add_rectangle _ _ _
  have hμW : subdiagramCount (dropFirstCol (dropFirstRow μ)) + subdiagramCount (rectangle (w+1) t) =
      subdiagramCount (dropFirstCol (dropFirstRow R)) := by
    dsimp only [μ,R]
    rw [dropFirstRow_columnNotch, dropFirstCol_columnNotch, show h+t+2=h+t+1+1 by omega]
    change _ = subdiagramCount (dropFirstCol (dropFirstRow (fromRows (List.replicate (h+t+1+1) (w+1+1)))))
    rw [dropFirstRow_replicate, dropFirstCol_replicate]
    exact columnNotch_count_add_rectangle _ _ _
  rw [← hμC, ← hμU, ← hμV, ← hμW]
  ring

/-- Within a fixed full frame and first-column extension, each notch depth
has the same offset from its first-row period. -/
theorem column_notch_common_row_offset (w h t b : ℕ) :
    let μ := extendCol (columnNotch (w+1) (h+1) t) b
    let R := extendCol (rectangle (w+2) (h+t+2)) b
    subdiagramCount μ + subdiagramCount (dropFirstRow R) =
      subdiagramCount R + subdiagramCount (dropFirstRow μ) := by
  intro μ R
  have he := column_notch_arm_count w h t 0 b
  have he' := column_notch_arm_count w h t 1 b
  change subdiagramCount (extendRow μ 0) + (0+1)*_ = subdiagramCount (extendRow R 0) at he
  change subdiagramCount (extendRow μ 1) + (1+1)*_ = subdiagramCount (extendRow R 1) at he'
  simp only [subdiagramCount_extendRow, zero_mul, one_mul, add_zero, zero_add] at he he'
  omega

end ColumnNotches

section CompleteRowRefinement

/-- A row-extension family of exact period `m` and residue `r`. -/
def RowProgressionSeed (μ : YoungDiagram) (m r : ℕ) : Prop :=
  subdiagramCount (dropFirstRow μ) = m ∧ subdiagramCount μ ≡ r [MOD m]

theorem RowProgressionSeed.realizes {μ : YoungDiagram} {m r n : ℕ}
    (h : RowProgressionSeed μ m r) (hbase : subdiagramCount μ ≤ n) (hn : n ≡ r [MOD m]) :
    ∃ a : ℕ, subdiagramCount (extendRow μ a) = n := by
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hbase).mp (h.2.trans hn.symm)
  refine ⟨a,?_⟩
  rw [subdiagramCount_extendRow,h.1,mul_comm a m,← ha,Nat.add_sub_of_le hbase]

/-- Seeding all lifts modulo `m*p` covers the entire original residue class
above a common starting bound. -/
theorem all_lifts_cover_row_progression {m p r : ℕ} (hp : 0 < p) (μ : Fin p → YoungDiagram)
    (h : ∀ i, RowProgressionSeed (μ i) (m*p) (r+m*i.val)) :
    ∃ N : ℕ, ∀ n ≥ N, n ≡ r [MOD m] →
      ∃ (i : Fin p) (a : ℕ), subdiagramCount (extendRow (μ i) a) = n := by
  classical
  let N := max r (Finset.univ.sup (fun i => subdiagramCount (μ i)))
  refine ⟨N,?_⟩
  intro n hn hmod
  have hnr : r ≤ n := (le_max_left _ _).trans hn
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hnr).mp hmod.symm
  have he : n = r+m*k := by omega
  let i : Fin p := ⟨k%p,Nat.mod_lt _ hp⟩
  have hni : n ≡ r+m*i.val [MOD m*p] := by
    rw [he]
    exact (((Nat.mod_modEq k p).symm.mul_left' m).add_left r)
  have hsize : subdiagramCount (μ i) ≤ n :=
    (Finset.le_sup (f := fun i => subdiagramCount (μ i)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hn)
  obtain ⟨a,ha⟩ := (h i).realizes hsize hni
  exact ⟨i,a,ha⟩

private theorem rectangle_column_period (w h b : ℕ) :
    subdiagramCount (dropFirstRow (extendCol (rectangle (w+1) (h+1)) b)) =
      (w+1+h).choose h + b*(w+h).choose h := by
  let μ := rectangle (w+1) (h+1)
  have hp : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (mem_replicated_rows.mpr ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩)
  have hr : dropFirstRow μ = rectangle (w+1) h := dropFirstRow_replicate _ _
  have hc : dropFirstCol (rectangle (w+1) h) = rectangle w h := dropFirstCol_replicate _ _
  change subdiagramCount (dropFirstRow (extendCol μ b)) = _
  rw [dropFirstRow_extendCol hp, hr, subdiagramCount_extendCol, hc, rectangle_count, rectangle_count]

private theorem rectangle_column_base (w h b : ℕ) :
    subdiagramCount (extendCol (rectangle (w+1) (h+1)) b) =
      (w+1+(h+1)).choose (h+1) + b*(w+(h+1)).choose (h+1) := by
  have hc : dropFirstCol (rectangle (w+1) (h+1)) = rectangle w (h+1) := dropFirstCol_replicate _ _
  rw [subdiagramCount_extendCol, hc, rectangle_count, rectangle_count]

private theorem rectangle_column_base_scaled (w h b : ℕ) :
    (h+1)*subdiagramCount (extendCol (rectangle (w+1) (h+1)) b) =
      (w+h+1)*subdiagramCount (dropFirstRow (extendCol (rectangle (w+1) (h+1)) b)) +
        (w+1+h).choose h := by
  rw [rectangle_column_base, rectangle_column_period]
  have hC := rectangle_count_choose_succ_height (w+1) h
  have hV := rectangle_count_choose_succ_height w h
  nlinarith only [hC, congrArg (b * ·) hV]

private theorem modEq_add_mul_right (a b m : ℕ) : a + b*m ≡ a [MOD m] := by
  exact ((Nat.modEq_iff_dvd' (Nat.le_add_right a (b*m))).mpr (by simp)).symm

/-- Infinitely many genuine parent progressions admit a complete binary split.
The parent uses interior `[3,3]`, and the two branches use `[8]` and `[2,2,2]`. -/
theorem exact_binary_refinement_shift_five (k : ℕ) :
    let m := 95 + 90*k
    RowProgressionSeed (extendCol (rectangle 4 3) (8+9*k)) m 5 ∧
    RowProgressionSeed (extendCol (rectangle 9 2) (20+20*k)) (2*m) 5 ∧
    RowProgressionSeed (extendCol (rectangle 3 4) (17+18*k)) (2*m) (5+m) := by
  intro m
  have h₀ := rectangle_column_period 3 2 (8+9*k)
  have h₁ := rectangle_column_period 8 1 (20+20*k)
  have h₂ := rectangle_column_period 2 3 (17+18*k)
  have c₀ := rectangle_column_base 3 2 (8+9*k)
  have c₁ := rectangle_column_base 8 1 (20+20*k)
  have c₂ := rectangle_column_base 2 3 (17+18*k)
  norm_num [Nat.choose] at h₀ h₁ h₂ c₀ c₁ c₂
  refine ⟨⟨by dsimp [m]; omega, ?_⟩, ⟨by dsimp [m]; omega, ?_⟩, ⟨by dsimp [m]; omega, ?_⟩⟩
  · rw [show subdiagramCount (extendCol (rectangle 4 3) (8+9*k)) = 5+2*m by dsimp [m]; omega]
    exact modEq_add_mul_right _ _ _
  · rw [show subdiagramCount (extendCol (rectangle 9 2) (20+20*k)) = 5+5*(2*m) by dsimp [m]; omega]
    exact modEq_add_mul_right _ _ _
  · rw [show subdiagramCount (extendCol (rectangle 3 4) (17+18*k)) = (5+m)+1*(2*m) by dsimp [m]; omega]
    exact modEq_add_mul_right _ _ _


private theorem rowProgressionSeed_extendCol_transpose (μ : YoungDiagram)
    (hμ : 0 < μ.colLen 0) (t : ℕ) :
    RowProgressionSeed (extendCol μ.transpose t)
      (subdiagramCount (dropFirstCol μ)+subdiagramCount (dropFirstCol (dropFirstRow μ))*t)
      (subdiagramCount μ+subdiagramCount (dropFirstRow μ)*t) := by
  have hpt : 0 < μ.transpose.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (by
      simpa only [YoungDiagram.mem_transpose,Prod.swap_prod_mk] using
        (YoungDiagram.mem_iff_lt_colLen.mpr hμ : (0,0) ∈ μ))
  have htrow : dropFirstRow μ.transpose = (dropFirstCol μ).transpose := by
    simp only [dropFirstCol,YoungDiagram.transpose_transpose]
  have htcol : dropFirstCol μ.transpose = (dropFirstRow μ).transpose := by
    simp only [dropFirstCol,YoungDiagram.transpose_transpose]
  have htinner : dropFirstCol (dropFirstRow μ.transpose) =
      (dropFirstCol (dropFirstRow μ)).transpose := by
    rw [htrow, show dropFirstCol (dropFirstCol μ).transpose =
      (dropFirstRow (dropFirstCol μ)).transpose by
        simp only [dropFirstCol,YoungDiagram.transpose_transpose], dropFirstRow_dropFirstCol]
  constructor
  · rw [dropFirstRow_extendCol hpt,subdiagramCount_extendCol,htinner,htrow,
      subdiagramCount_transpose,subdiagramCount_transpose,mul_comm t]
  · rw [subdiagramCount_extendCol,htcol,subdiagramCount_transpose,subdiagramCount_transpose,mul_comm t]

private theorem transposed_row_progression_seed_of_arm_coefficients (μ : YoungDiagram)
    (hμ : 0 < μ.colLen 0) (b m r U : ℕ)
    (hu : subdiagramCount (dropFirstRow μ) =
      subdiagramCount (dropFirstCol (dropFirstRow μ))*U)
    (hc : subdiagramCount μ = r+U*subdiagramCount (dropFirstCol μ))
    (hm : subdiagramCount (dropFirstCol μ)+b*subdiagramCount (dropFirstCol (dropFirstRow μ)) = m) :
    RowProgressionSeed (extendCol μ.transpose b) m r := by
  have h := rowProgressionSeed_extendCol_transpose μ hμ b
  have hm' : subdiagramCount (dropFirstCol μ)+subdiagramCount (dropFirstCol (dropFirstRow μ))*b = m := by
    simpa only [mul_comm b] using hm
  rw [hm'] at h
  have hb : subdiagramCount μ+subdiagramCount (dropFirstRow μ)*b = r+U*m := by
    rw [hc,hu,← hm]
    ring
  rw [hb] at h
  exact ⟨h.1,h.2.trans (modEq_add_mul_right _ _ _)⟩

private theorem row_seed_of_modEq_one (r M : ℕ) (hr : 0 < r) (hM : 2*r ≤ M)
    (hmod : M ≡ 1 [MOD 2*r-1]) :
    ∃ b : ℕ, RowProgressionSeed (extendCol (rectangle (2*r-1) 2) b) M r := by
  let s := 2*r-1
  have hs : 0 < s := by dsimp [s]; omega
  have hs' : s+1 = 2*r := by dsimp [s]; omega
  have hge : s+1 ≤ M := hs' ▸ hM
  have hrowmod : s+1 ≡ M [MOD s] := by
    have he := modEq_add_mul_right 1 1 s
    rw [one_mul,add_comm 1 s] at he
    exact he.trans hmod.symm
  obtain ⟨b, hb⟩ := (Nat.modEq_iff_dvd' hge).mp hrowmod
  have hb' : s+1+b*s = M := by
    change M-(s+1) = s*b at hb
    rw [mul_comm b s, ← hb, Nat.add_sub_of_le hge]
  have hpred : s-1+1 = s := Nat.sub_add_cancel hs
  have hp := rectangle_column_period (s-1) 1 b
  simp only [hpred,Nat.choose_one_right] at hp
  rw [hb'] at hp
  have hc := rectangle_column_base_scaled (s-1) 1 b
  simp only [hpred,Nat.choose_one_right,hp,hs'] at hc
  refine ⟨b,hp,?_⟩
  rw [show subdiagramCount (extendCol (rectangle s 2) b) = r+r*M by
    nlinarith only [hc]]
  exact modEq_add_mul_right _ _ _


/-- Integer and half-integer arm ratios of a single frame give the parent and
one child, using transposition. An even-width row supplies the other child. -/
theorem exists_exact_binary_refinement_of_half_integral_arm (μ : YoungDiagram)
    (hμ : 0 < μ.colLen 0) (d U V r B : ℕ)
    (hW : subdiagramCount (dropFirstCol (dropFirstRow μ)) = 2*d)
    (hU : subdiagramCount (dropFirstRow μ) = 2*d*U)
    (hV : subdiagramCount (dropFirstCol μ) = d*(2*V+1))
    (hC : subdiagramCount μ = r+U*(d*(2*V+1)))
    (hr : 0 < r) (hcop : (2*d).Coprime (2*r-1)) :
    ∃ m > B, ∃ bP b₀ b₁ : ℕ,
      RowProgressionSeed (extendCol μ.transpose bP) m r ∧
      RowProgressionSeed (extendCol (rectangle (2*r-1) 2) b₀) (2*m) r ∧
      RowProgressionSeed (extendCol μ b₁) (2*m) (r+m) := by
  let s := 2*r-1
  let w := 2*d
  let v := d*(2*V+1)
  have hd : 0 < d := by
    have h := count_pos (dropFirstCol (dropFirstRow μ))
    omega
  have hs : 0 < s := by dsimp [s]; omega
  have hs' : s+1 = 2*r := by dsimp [s]; omega
  have hodd : (2:ℕ).Coprime s := Nat.coprime_two_left.mpr (by
    change Odd (2*r-1)
    exact ⟨r-1,by omega⟩)
  obtain ⟨b, hb⟩ := exists_linear_modEq (2*v) (2*w) 1 s hs
    (Nat.coprime_mul_iff_left.mpr ⟨hodd,hcop⟩)
  let bP := b+(B+U+r+1)*s
  let m := v+bP*w
  have hw : 0 < w := by dsimp [w]; omega
  have hbP : B+U+r+1 ≤ bP :=
    (Nat.le_mul_of_pos_right _ hs).trans (Nat.le_add_left _ _)
  have hm : bP ≤ m :=
    (Nat.le_mul_of_pos_right _ hw).trans (Nat.le_add_left _ _)
  have hres : 2*m ≡ 1 [MOD s] := by
    have he : 2*m = ((B+U+r+1)*(2*w))*s + (2*v+b*(2*w)) := by dsimp [m,bP]; ring
    rw [he,add_comm]
    exact (modEq_add_mul_right _ _ _).trans hb
  let b₁ := 2*V+1+2*bP-U
  have hb₁ : U+b₁ = 2*V+1+2*bP := by omega
  have hperiod (b' : ℕ) : subdiagramCount (dropFirstRow (extendCol μ b')) = w*(U+b') := by
    rw [dropFirstRow_extendCol hμ, subdiagramCount_extendCol, hU, hW]
    dsimp [w]
    ring
  have hbase (b' : ℕ) : subdiagramCount (extendCol μ b') = r+v*(U+b') := by
    rw [subdiagramCount_extendCol, hC, hV]
    dsimp [v]
    ring
  have hP := transposed_row_progression_seed_of_arm_coefficients μ hμ bP m r U
    (by rw [hU,hW]) (by rw [hC,hV]) (by rw [hV,hW])
  have h₁ : RowProgressionSeed (extendCol μ b₁) (2*m) (r+m) := by
    constructor
    · rw [hperiod,hb₁]
      dsimp [m,w,v]
      ring
    · rw [hbase,hb₁,show r+v*(2*V+1+2*bP) = (r+m)+V*(2*m) by dsimp [m,v,w]; ring]
      exact modEq_add_mul_right _ _ _
  obtain ⟨b₀,h₀⟩ := row_seed_of_modEq_one r (2*m) hr (by omega) hres
  exact ⟨m,by omega,bP,b₀,b₁,hP,h₀,h₁⟩

/-- A single interior supplies all nonzero branches of a prime refinement.
The branch periods can be proper divisors of the refined modulus, and the
parent period can absorb any prescribed positive factor coprime to the prime. -/
theorem exists_complete_prime_refinement_of_arm_ratios (μ : YoungDiagram)
    (hμ : 0 < μ.colLen 0) {p : ℕ} (hp : p.Prime) (d U V j r M B : ℕ)
    (hj : 0 < j) (hjp : j < p)
    (hW : subdiagramCount (dropFirstCol (dropFirstRow μ)) = p*d)
    (hU : subdiagramCount (dropFirstRow μ) = p*d*U)
    (hV : subdiagramCount (dropFirstCol μ) = d*(p*V+j))
    (hC : subdiagramCount μ = r+U*(d*(p*V+j)))
    (hr : 0 < r) (hcop : (p*d).Coprime (2*r-1)) (hM : 0 < M) (hMp : M.Coprime p) :
    ∃ m > B, M ∣ m ∧ ∃ bP : ℕ, RowProgressionSeed (extendCol μ.transpose bP) m r ∧
      ∀ i : Fin p, ∃ ν : YoungDiagram, ∃ q : ℕ, q ∣ p*m ∧ ¬ q ∣ m ∧
        RowProgressionSeed ν q (r+m*i.val) := by
  classical
  let s := 2*r-1
  let w := p*d
  let v := d*(p*V+j)
  have hs : 0 < s := by dsimp [s]; omega
  have hw : 0 < w := by dsimp only [w]; rw [← hW]; exact count_pos _
  have hd : 0 < d := Nat.pos_of_mul_pos_left hw
  obtain ⟨hps,hds⟩ := Nat.coprime_mul_iff_left.mp hcop
  let I := {i : Fin p // i.val ≠ 0}
  have hgi (i : I) : ∃ g : ℕ, 0 < g ∧ g*i.val.val ≡ j [MOD p] ∧
      g.Coprime p ∧ g.Coprime s := by
    have hi : i.val.val.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hh =>
      (not_le_of_gt i.val.isLt) (Nat.le_of_dvd (Nat.pos_of_ne_zero i.property) hh))).symm
    obtain ⟨a,ha⟩ := exists_linear_modEq i.val.val (s*i.val.val) j p hp.pos
      (Nat.coprime_mul_iff_left.mpr ⟨hps.symm,hi⟩)
    let g := 1+a*s
    have hmod : g*i.val.val ≡ j [MOD p] := by
      simpa only [g,add_mul,one_mul,mul_assoc] using ha
    have hgp : g.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hh => by
      have hz := Nat.modEq_zero_iff_dvd.mpr (hh.trans (dvd_mul_right g i.val.val))
      exact (not_le_of_gt hjp) (Nat.le_of_dvd hj (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hz))))).symm
    have hgs : g.Coprime s := by
      have he := modEq_add_mul_right 1 a s
      change g % s = 1 % s at he
      unfold Nat.Coprime
      rw [Nat.gcd_comm g s,Nat.gcd_rec,he,← Nat.gcd_rec]
      simp
    exact ⟨g,by dsimp [g]; omega,hmod,hgp,hgs⟩
  choose g hgp hgmod hgP hgS using hgi
  let T := ∏ i : I, g i
  have hT : 0 < T := Finset.prod_pos (fun i _ => hgp i)
  have hTP : T.Coprime p := Nat.coprime_prod_left_iff.mpr (fun i _ => hgP i)
  have hTS : T.Coprime s := Nat.coprime_prod_left_iff.mpr (fun i _ => hgS i)
  let A := M*T
  have hA : 0 < A := Nat.mul_pos hM hT
  have hAP : A.Coprime p := Nat.coprime_mul_iff_left.mpr ⟨hMp,hTP⟩
  obtain ⟨kp,hkp⟩ := exists_linear_modEq 0 A j p hp.pos hAP
  obtain ⟨ks,hks⟩ := exists_linear_modEq 0 (p*d*T) 1 s hs
    (Nat.coprime_mul_iff_left.mpr ⟨hcop,hTS⟩)
  let k₀ := Nat.chineseRemainder hps kp ks
  let H := B+U+r+(p*V+j)+1
  let k := k₀.val+H*(p*s)
  have hk : H ≤ k := (Nat.le_mul_of_pos_right _ (Nat.mul_pos hp.pos hs)).trans (Nat.le_add_left _ _)
  have hkP : k ≡ kp [MOD p] := by
    rw [show k = k₀.val+(H*s)*p by dsimp [k]; ring]
    exact (modEq_add_mul_right _ _ _).trans k₀.property.1
  have hkS : k ≡ ks [MOD s] := by
    rw [show k = k₀.val+(H*p)*s by dsimp [k]; ring]
    exact (modEq_add_mul_right _ _ _).trans k₀.property.2
  let m₀ := d*(T*k)
  let m := d*(A*k)
  have hmEq : m = M*m₀ := by dsimp [m,A,m₀]; ring
  have hkm₀ : k ≤ m₀ := (Nat.le_mul_of_pos_left _ hT).trans (Nat.le_mul_of_pos_left _ hd)
  have hTk : k ≤ A*k := Nat.le_mul_of_pos_left _ hA
  have hm : A*k ≤ m := Nat.le_mul_of_pos_left _ hd
  have hmB : B < m := by dsimp [H] at hk; omega
  have hmS : p*m₀ ≡ 1 [MOD s] := by
    have he := (hkS.mul_left (p*d*T)).trans (by simpa only [zero_add,mul_comm ks] using hks)
    rw [show p*m₀ = (p*d*T)*k by dsimp [m₀]; ring]
    exact he
  have hparentphase : p*V+j ≡ A*k [MOD p] := by
    have he : A*k ≡ j [MOD p] :=
      (hkP.mul_left A).trans (by simpa only [zero_add,mul_comm kp A] using hkp)
    rw [add_comm,mul_comm p V]
    exact (modEq_add_mul_right _ _ _).trans he.symm
  have hsmall : p*V+j ≤ A*k := by dsimp [H] at hk; omega
  obtain ⟨bP,hbP⟩ := (Nat.modEq_iff_dvd' hsmall).mp hparentphase
  have hparentm : m = v+bP*w := by
    have he : A*k = p*V+j+p*bP := by omega
    dsimp only [m,v,w]
    rw [he]
    ring
  have hkpos : 0 < k := by dsimp only [H] at hk; omega
  have hnew {q g' : ℕ} (hq : 0 < q) (hg : g'.Coprime p) (he : p*m = q*g') : ¬ q ∣ m := by
    rintro ⟨c,hc⟩
    have hc' : q*(p*c) = q*g' := by rw [← he,hc]; ring
    have hdvd : p ∣ g' := ⟨c,(Nat.eq_of_mul_eq_mul_left hq hc').symm⟩
    exact hp.coprime_iff_not_dvd.mp hg.symm hdvd
  have hP := transposed_row_progression_seed_of_arm_coefficients μ hμ bP m r U
    (by rw [hU,hW]) (by rw [hC,hV]) (by rw [hV,hW,hparentm])
  refine ⟨m,hmB,⟨m₀,hmEq⟩,bP,hP,?_⟩
  intro i
  by_cases hi : i.val = 0
  · have hrm : r ≤ m₀ := by
      dsimp only [H] at hk
      omega
    have hlarge : 2*r ≤ p*m₀ :=
      (Nat.mul_le_mul_left 2 hrm).trans (Nat.mul_le_mul_right m₀ hp.two_le)
    obtain ⟨b,hb⟩ := row_seed_of_modEq_one r (p*m₀) hr hlarge hmS
    have he : p*m = (p*m₀)*M := by rw [hmEq]; ring
    have hq : 0 < p*m₀ := Nat.mul_pos hp.pos (hkpos.trans_le hkm₀)
    exact ⟨_,p*m₀,⟨M,he⟩,hnew hq hMp he,by simpa only [hi,mul_zero,add_zero] using hb⟩
  · let i' : I := ⟨i,hi⟩
    have hdiv : g i' ∣ T := Finset.dvd_prod_of_mem g (Finset.mem_univ i')
    obtain ⟨t,ht⟩ : g i' ∣ A := hdiv.trans (dvd_mul_left T M)
    have htpos : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hA)
    let L := t*k
    let q := w*L
    have hqm : p*m = q*g i' := by dsimp [m,q,w,L]; rw [ht]; ring
    have hdvd : q ∣ p*m := ⟨g i',hqm⟩
    have hqpos : 0 < q := Nat.mul_pos hw (Nat.mul_pos htpos hkpos)
    have hL : U ≤ L := by
      have he := Nat.le_mul_of_pos_left k htpos
      dsimp [H] at hk
      exact (by omega : U ≤ k).trans he
    let b := L-U
    have hb : U+b = L := Nat.add_sub_of_le hL
    refine ⟨extendCol μ b,q,hdvd,hnew hqpos (hgP i') hqm,⟨?_,?_⟩⟩
    · rw [dropFirstRow_extendCol hμ,subdiagramCount_extendCol,hU,hW]
      change w*U+b*w = w*L
      rw [← hb]
      ring
    · have hphase : p*V+j ≡ g i'*i.val [MOD p] := by
        rw [add_comm,mul_comm p V]
        exact (modEq_add_mul_right _ _ _).trans (hgmod i').symm
      have hphase' := (hphase.mul_left' (d*L)).add_left r
      have hbase : subdiagramCount (extendCol μ b) = r+(d*L)*(p*V+j) := by
        rw [subdiagramCount_extendCol,hC,hV,← hb]
        ring
      rw [hbase, show m*i.val = (d*L)*(g i'*i.val) by dsimp [m,L]; rw [ht]; ring,
        show q = d*L*p by dsimp [q,w]; ring]
      exact hphase'

/-- A rectangular interior of width `a` and height `p-1` gives complete
prime refinements when `p-1` is a positive multiple of `a+1`. -/
theorem exists_rectangular_complete_prime_refinement_of_width {p a c : ℕ}
    (hp : p.Prime) (ha₂ : 2 ≤ a) (hc₀ : 0 < c) (hpc : p = c*(a+1)+1)
    (M B : ℕ) (hM : 0 < M) (hMp : M.Coprime p) :
    let d := (a+(p-1)).choose (p-1) / p
    let r := (c+1)*d
    ∃ m > B, M ∣ m ∧ ∃ bP : ℕ,
      RowProgressionSeed (extendCol (rectangle (a+1) p).transpose bP) m r ∧
      ∀ i : Fin p, ∃ ν : YoungDiagram, ∃ q : ℕ, q ∣ p*m ∧ ¬ q ∣ m ∧
        RowProgressionSeed ν q (r+m*i.val) := by
  intro d r
  let b := p-1
  let W := (a+b).choose b
  have hap : a < p := by
    have h := Nat.le_mul_of_pos_left (a+1) hc₀
    omega
  have hb : b+1 = p := by dsimp [b]; omega
  have hab : a+b = (a-1)+p := by dsimp [b]; omega
  have hab' : a+b+1 = (a+1)*(c+1) := by
    rw [show a+b+1 = a+p by dsimp [b]; omega, hpc]
    ring
  have hWpos : 0 < W := Nat.choose_pos (Nat.le_add_left _ _)
  have hdiv : p ∣ W := by
    have he := hp.dvd_choose_add (a := b) (b := a) (by dsimp [b]; omega) hap
      (by rw [add_comm b a, hab]; omega)
    simpa only [W, add_comm b a] using he
  have hWd : p*d = W := Nat.mul_div_cancel' hdiv
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hWd.symm ▸ hWpos)
  have hsmall : (a+b).choose (a-1) = a*d := by
    have he := Nat.choose_succ_right_eq (a+b) (a-1)
    rw [show a-1+1 = a by omega,show a+b-(a-1) = p by omega,
      Nat.choose_symm_add, ← show W = (a+b).choose b from rfl, ← hWd] at he
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p*(a+b).choose (a-1) = (a+b).choose (a-1)*p := mul_comm _ _
      _ = (p*d)*a := he.symm
      _ = p*(a*d) := by ring
  let : Fact p.Prime := ⟨hp⟩
  have hmod : a*d ≡ 1 [MOD p] := by
    rw [← hsmall, hab]
    have he : ((a-1)+p).choose (a-1) ≡
        (((a-1)+p)%p).choose ((a-1)%p) * (((a-1)+p)/p).choose ((a-1)/p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hrange : a-1 < p := by omega
    rw [show a-1+p = (a-1)+1*p by ring, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ hp.pos, Nat.mod_eq_of_lt hrange, Nat.div_eq_of_lt hrange,
      Nat.choose_self, Nat.choose_zero_right, mul_one, one_mul] at he
    simpa only [one_mul, mul_one] using he
  have hr : 0 < r := Nat.mul_pos (by omega) hd
  have hs : 1 ≤ 2*r := by omega
  have hcopP : p.Coprime (2*r-1) := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have haZ : (a:ZMod p)*(d:ZMod p) = 1 := by
      have he := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
      push_cast at he
      exact he
    have hcZ : (c:ZMod p)*((a:ZMod p)+1)+1 = 0 := by
      rw [← Nat.cast_one,← Nat.cast_add,← Nat.cast_mul,← Nat.cast_add,← hpc,
        ZMod.natCast_self]
    have hsZ : 2*((c:ZMod p)+1)*(d:ZMod p)-1 = 0 := by
      have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_sub hs] at he
      dsimp only [r] at he
      push_cast at he
      linear_combination he
    have heZ : 2*((c:ZMod p)+1) = a := by
      linear_combination (a:ZMod p)*hsZ - (2*((c:ZMod p)+1))*haZ
    have hprod : (a:ZMod p)*((a:ZMod p)-1) = 0 := by
      linear_combination -((a:ZMod p)+1)*heZ + 2*hcZ
    have hdvd : p ∣ a*(a-1) := (ZMod.natCast_eq_zero_iff _ p).mp (by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one]
      exact hprod)
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact (not_le_of_gt hap) (Nat.le_of_dvd (by omega) h)
    · exact (by omega : ¬p ≤ a-1) (Nat.le_of_dvd (by omega) h))
  have hcopD : d.Coprime (2*r-1) := by
    have he : (2*r).Coprime (2*r-1) :=
      (Nat.coprime_self_sub_right hs).mpr (Nat.coprime_one_right _)
    exact he.coprime_dvd_left ⟨2*(c+1),by dsimp [r]; ring⟩
  let μ := rectangle (a+1) (b+1)
  have hμ : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (mem_replicated_rows.mpr ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩)
  have hrow : dropFirstRow μ = rectangle (a+1) b := dropFirstRow_replicate _ _
  have hcol : dropFirstCol μ = rectangle a (b+1) := dropFirstCol_replicate _ _
  have hinner : dropFirstCol (rectangle (a+1) b) = rectangle a b := dropFirstCol_replicate _ _
  have hw : subdiagramCount (dropFirstCol (dropFirstRow μ)) = p*d := by
    rw [hrow,hinner,rectangle_count,hWd]
  have hu : subdiagramCount (dropFirstRow μ) = p*d*(c+1) := by
    rw [hrow, rectangle_count]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a+1 by omega)
    rw [rectangle_count_choose_succ_width a b, hab', show (a+b).choose b = W from rfl, ← hWd]
    ring
  have hv : subdiagramCount (dropFirstCol μ) = d*(p+a) := by
    rw [hcol, rectangle_count]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b+1 by omega)
    rw [rectangle_count_choose_succ_height a b, hb, show (a+b).choose b = W from rfl, ← hWd]
    rw [show a+b+1 = p+a by omega]
    ring
  have hc : subdiagramCount μ = r+(c+1)*(d*(p+a)) := by
    dsimp only [μ]
    rw [rectangle_count]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (a+1)*(b+1) by positivity)
    rw [rectangle_count_choose_succ_both a b, hab', hb, show (a+b).choose b = W from rfl, ← hWd]
    change _ = (a+1)*p*((c+1)*d+(c+1)*(d*(p+a)))
    rw [show a+b+2 = p+a+1 by omega]
    ring
  have h := exists_complete_prime_refinement_of_arm_ratios μ hμ hp d (c+1) 1 a r M B
    (by omega) hap hw hu (by simpa only [mul_one] using hv)
    (by simpa only [mul_one] using hc) hr
    (Nat.coprime_mul_iff_left.mpr ⟨hcopP,hcopD⟩) hM hMp
  simpa only [μ,hb] using h

/-- The widths `p-2` and heights `p-1` give seeded refinements of
arbitrarily large prime arity. -/
theorem exists_rectangular_complete_prime_refinement {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (M B : ℕ) (hM : 0 < M) (hMp : M.Coprime p) :
    let d := (2*p-3).choose (p-1) / p
    let r := 2*d
    p < r ∧ ∃ m > B, M ∣ m ∧ ∃ bP : ℕ,
      RowProgressionSeed (extendCol (rectangle (p-1) p).transpose bP) m r ∧
      ∀ i : Fin p, ∃ ν : YoungDiagram, ∃ q : ℕ, q ∣ p*m ∧ ¬ q ∣ m ∧
        RowProgressionSeed ν q (r+m*i.val) := by
  intro d r
  have hdiv : p ∣ (2*p-3).choose (p-1) :=
    hp.dvd_choose (by omega) (by omega) (by omega)
  have hWd : p*d = (2*p-3).choose (p-1) := Nat.mul_div_cancel' hdiv
  have hlow := Nat.choose_le_choose (p-1) (by omega : p+1 ≤ 2*p-3)
  have hsymm : (p+1).choose (p-1) = (p+1).choose 2 := Nat.choose_symm_of_eq_add (by omega)
  have htwo : (p+1).choose 2 * 2 = (p+1)*p := by
    simpa only [show (1:ℕ)+1 = 2 by decide, Nat.choose_one_right, Nat.add_sub_cancel] using
      Nat.choose_succ_right_eq (p+1) 1
  have hge := Nat.mul_le_mul_right 2 hlow
  rw [hsymm,htwo,← hWd,mul_assoc,mul_comm (p+1) p] at hge
  have hgr : p < r := by
    change p < 2*d
    rw [mul_comm 2 d]
    exact (Nat.lt_succ_self _).trans_le (Nat.le_of_mul_le_mul_left hge hp.pos)
  refine ⟨hgr,?_⟩
  simpa only [show p-2+(p-1) = 2*p-3 by omega, show p-2+1 = p-1 by omega] using
    exists_rectangular_complete_prime_refinement_of_width (a := p-2) (c := 1) hp
      (by omega) (by decide) (by omega) M B hM hMp

private def nonmultipleIndices (ℓ e D : ℕ) : Finset ℕ :=
  (Finset.range (D * ℓ^e)).filter (fun i => ¬ ℓ^e ∣ i)

private def nonmultipleFactorProduct (ℓ e D y : ℕ) : ℕ :=
  ∏ i ∈ nonmultipleIndices ℓ e D,
    ((D * ℓ^e - i) / ℓ^(i.factorization ℓ) + y * (ℓ^e / ℓ^(i.factorization ℓ)))

private theorem nonmultipleIndex_data {ℓ e D i : ℕ} (hℓ : ℓ.Prime) (hi : i ∈ nonmultipleIndices ℓ e D) :
    let P := ℓ^e
    let s := ℓ^(i.factorization ℓ)
    i < D*P ∧ s ∣ i ∧ s ∣ P ∧ ℓ ∣ P/s ∧ ((D*P-i)/s).Coprime ℓ := by
  dsimp only
  obtain ⟨hiRange, hiNot⟩ := Finset.mem_filter.mp hi
  have hiLt := Finset.mem_range.mp hiRange
  have hi0 : i ≠ 0 := fun hz => hiNot (hz ▸ dvd_zero _)
  have he : i.factorization ℓ < e :=
    lt_of_not_ge (fun h => hiNot ((hℓ.pow_dvd_iff_le_factorization hi0).mpr h))
  let s := ℓ^(i.factorization ℓ)
  let P := ℓ^e
  have hs : 0 < s := pow_pos hℓ.pos _
  have hsi : s ∣ i := Nat.ordProj_dvd i ℓ
  have hsP : s ∣ P := Nat.pow_dvd_pow ℓ he.le
  have hℓq : ℓ ∣ P/s := by
    rw [show P = s*ℓ^(e-i.factorization ℓ) by dsimp [P,s]; rw [← pow_add, Nat.add_sub_of_le he.le],
      Nat.mul_div_cancel_left _ hs]
    exact dvd_pow_self _ (by omega)
  have hdiv : s ∣ D*P-i := Nat.dvd_sub (hsP.trans (dvd_mul_left _ _)) hsi
  have heq : D*(P/s) = (D*P-i)/s+i/s := by
    apply Nat.eq_of_mul_eq_mul_left hs
    calc
      s*(D*(P/s)) = D*(s*(P/s)) := by ring
      _ = D*P := by rw [Nat.mul_div_cancel' hsP]
      _ = (D*P-i)+i := (Nat.sub_add_cancel hiLt.le).symm
      _ = s*((D*P-i)/s+i/s) := by rw [Nat.mul_add, Nat.mul_div_cancel' hdiv, Nat.mul_div_cancel' hsi]
  have hunit : ¬ ℓ ∣ (D*P-i)/s := by
    intro hn
    have his : ℓ ∣ i/s := by
      have h : ℓ ∣ (D*P-i)/s+i/s := by
        rw [← heq]
        exact hℓq.trans (dvd_mul_left _ _)
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h hn
    exact Nat.not_dvd_ordCompl hℓ hi0 his
  exact ⟨hiLt,hsi,hsP,hℓq,(hℓ.coprime_iff_not_dvd.mpr hunit).symm⟩

-- Separate the multiples of the selected prime power before cancelling
-- that power from the remaining factors.
private theorem descFactorial_split_at_multiples {ℓ : ℕ} (hℓ : ℓ.Prime) (e D y : ℕ) :
    ((D+y)*ℓ^e).descFactorial (D*ℓ^e) =
      (ℓ^e)^D * (D+y).descFactorial D *
        (∏ i ∈ nonmultipleIndices ℓ e D, ℓ^(i.factorization ℓ)) * nonmultipleFactorProduct ℓ e D y := by
  let P := ℓ^e
  have hP : 0 < P := pow_pos hℓ.pos _
  let ns := (Finset.range (D*P)).filter (fun i => P ∣ i)
  have hn :
      (∏ i ∈ ns, ((D+y)*P-i)) = P^D * (D+y).descFactorial D := by
    rw [Nat.descFactorial_eq_prod_range, ← show (∏ _ ∈ Finset.range D, P) = P^D by simp,
      ← Finset.prod_mul_distrib]
    symm
    refine Finset.prod_bij (fun i _ => i*P) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hi) hP),dvd_mul_left _ _⟩
    · intro a ha b hb hab
      exact Nat.eq_of_mul_eq_mul_right hP hab
    · intro i hi
      obtain ⟨hiRange, k, hk⟩ := Finset.mem_filter.mp hi
      have hlt : P*k < D*P := hk ▸ Finset.mem_range.mp hiRange
      rw [mul_comm P k] at hlt
      exact ⟨k,Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_right hlt),by rw [mul_comm k P, ← hk]⟩
    · intro i hi
      rw [mul_comm P (D+y-i), Nat.mul_sub_right_distrib]
  have hu :
      (∏ i ∈ nonmultipleIndices ℓ e D, ((D+y)*P-i)) =
        (∏ i ∈ nonmultipleIndices ℓ e D, ℓ^(i.factorization ℓ)) * nonmultipleFactorProduct ℓ e D y := by
    rw [nonmultipleFactorProduct, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨hiLt, hsi, hsP, _, _⟩ := nonmultipleIndex_data hℓ hi
    change i < D*P at hiLt
    let s := ℓ^(i.factorization ℓ)
    have hdiv : s ∣ D*P-i := Nat.dvd_sub (hsP.trans (dvd_mul_left _ _)) hsi
    change (D+y)*P-i = s*((D*P-i)/s+y*(P/s))
    calc
      _ = (D*P-i)+y*P := by rw [Nat.add_mul]; omega
      _ = _ := by
        rw [Nat.mul_add, Nat.mul_div_cancel' hdiv, ← mul_assoc, mul_comm s y,
          mul_assoc, Nat.mul_div_cancel' hsP]
  change ((D+y)*P).descFactorial (D*P) = _
  rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_filter_mul_prod_filter_not
    (Finset.range (D*P)) (fun i => P ∣ i) (fun i => (D+y)*P-i)]
  change (∏ i ∈ ns, ((D+y)*P-i)) * (∏ i ∈ nonmultipleIndices ℓ e D, ((D+y)*P-i)) = _
  rw [hn, hu]
  ring

private theorem choose_split_at_multiples {ℓ : ℕ} (hℓ : ℓ.Prime) (e D y : ℕ) :
    ((D+y)*ℓ^e).choose (D*ℓ^e) * nonmultipleFactorProduct ℓ e D 0 =
      (D+y).choose D * nonmultipleFactorProduct ℓ e D y := by
  let P := ℓ^e
  let S := ∏ i ∈ nonmultipleIndices ℓ e D, ℓ^(i.factorization ℓ)
  let K := P^D * D.factorial * S
  have hP : 0 < P := pow_pos hℓ.pos _
  have hS : 0 < S := Finset.prod_pos fun i hi => pow_pos hℓ.pos _
  have hK : 0 < K := Nat.mul_pos (Nat.mul_pos (pow_pos hP _) D.factorial_pos) hS
  have h0 := descFactorial_split_at_multiples hℓ e D 0
  have hy := descFactorial_split_at_multiples hℓ e D y
  simp only [add_zero, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_self, mul_one] at h0
  rw [Nat.descFactorial_eq_factorial_mul_choose, h0, Nat.descFactorial_eq_factorial_mul_choose] at hy
  exact Nat.eq_of_mul_eq_mul_left hK (by simpa only [K,P,S,mul_assoc,mul_left_comm,mul_comm] using hy)

private theorem nonmultipleFactorProduct_coprime {ℓ : ℕ} (hℓ : ℓ.Prime) (e D : ℕ) :
    (nonmultipleFactorProduct ℓ e D 0).Coprime ℓ := by
  simpa only [nonmultipleFactorProduct, zero_mul, add_zero] using
    (Nat.coprime_prod_left_iff.mpr fun i hi => (nonmultipleIndex_data hℓ hi).2.2.2.2)

private theorem nonmultipleFactorProduct_modEq {ℓ e D x y m : ℕ} (hℓ : ℓ.Prime)
    (h : x ≡ y [MOD m]) :
    nonmultipleFactorProduct ℓ e D x ≡ nonmultipleFactorProduct ℓ e D y [MOD ℓ*m] := by
  unfold nonmultipleFactorProduct
  apply Nat.ModEq.prod
  intro i hi
  obtain ⟨t, ht⟩ := (nonmultipleIndex_data hℓ hi).2.2.2.1
  rw [ht, ← mul_assoc, ← mul_assoc, mul_comm ℓ m]
  simpa only [mul_assoc, mul_comm t ℓ] using ((h.mul_right t).mul_right' ℓ).add_left ((D*ℓ^e-i)/ℓ^(i.factorization ℓ))

private theorem cancel_factorization_congruence {ℓ f a b C : ℕ}
    (hℓ : ℓ.Prime) (hC : C ≠ 0)
    (h : a*C ≡ b*C [MOD ℓ^(f+C.factorization ℓ)]) : a ≡ b [MOD ℓ^f] := by
  let s := ℓ^(C.factorization ℓ)
  let u := C/s
  have hs : 0 < s := pow_pos hℓ.pos _
  have hsu : s*u = C := Nat.mul_div_cancel' (Nat.ordProj_dvd C ℓ)
  have hu : ℓ.Coprime u := Nat.coprime_ordCompl hℓ hC
  have hh : a*(u*s) ≡ b*(u*s) [MOD ℓ^f*s] := by
    rw [mul_comm u s, hsu, show ℓ^f*s = ℓ^(f+C.factorization ℓ) by dsimp [s]; rw [pow_add]]
    exact h
  rw [← mul_assoc, ← mul_assoc] at hh
  exact Nat.ModEq.cancel_right_of_coprime (hu.pow_left f)
    (hh.mul_right_cancel' hs.ne')

private theorem choose_of_high_congruence {ℓ f A B D : ℕ}
    (hℓ : ℓ.Prime) (hA : D ≤ A) (hB : D ≤ B)
    (h : A ≡ B [MOD ℓ^(f+D.factorial.factorization ℓ)]) :
    A.choose D ≡ B.choose D [MOD ℓ^f] := by
  apply cancel_factorization_congruence hℓ D.factorial_ne_zero
  rw [mul_comm (A.choose D), mul_comm (B.choose D),
    ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  apply Nat.ModEq.prod
  intro i hi
  exact h.sub_right ((Finset.mem_range.mp hi).le.trans hA) ((Finset.mem_range.mp hi).le.trans hB)

private theorem choose_near_one {ℓ f D y K : ℕ}
    (hℓ : ℓ.Prime) (hK : f+y.factorial.factorization ℓ ≤ K)
    (hD : D ≡ 1 [MOD ℓ^K]) :
    (D+y).choose D ≡ y+1 [MOD ℓ^f] := by
  rw [Nat.choose_symm_add]
  apply cancel_factorization_congruence hℓ y.factorial_ne_zero
  rw [mul_comm ((D+y).choose y), ← Nat.ascFactorial_eq_factorial_mul_choose D]
  have he : (2:ℕ).ascFactorial y = (y+1)*y.factorial := by
    rw [show (2:ℕ) = 1+1 by decide, Nat.ascFactorial_eq_factorial_mul_choose,
      add_comm 1 y, Nat.choose_succ_self_right, mul_comm]
  rw [← he, Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range]
  apply Nat.ModEq.prod
  intro i hi
  exact (((hD.of_dvd (Nat.pow_dvd_pow ℓ hK)).add_right 1).add_right i)

private theorem exists_bounded_modEq_of_unit_digit_step (ℓ d : ℕ) (hℓ : 0 < ℓ)
    (hcop : d.Coprime ℓ) (F G : ℕ → ℕ)
    (hF : ∀ c t k : ℕ, F (c+t*ℓ^k) ≡ F c+(d*t)*ℓ^k [MOD ℓ^(k+1)])
    (hG : ∀ c t k : ℕ, G (c+t*ℓ^k) ≡ G c [MOD ℓ^(k+1)]) :
    ∀ k : ℕ, ∃ c < ℓ^k, F c ≡ G c [MOD ℓ^k] := by
  have hsol (k : ℕ) : ∃ c : ℕ, F c ≡ G c [MOD ℓ^k] := by
    induction k with
    | zero => exact ⟨0, by simp [Nat.ModEq, Nat.mod_one]⟩
    | succ k ih =>
      obtain ⟨c,hc⟩ := ih
      let N := ℓ^(k+1)
      let u := G c+F c*N
      have hN : 0 < N := pow_pos hℓ _
      have hu : F c ≤ u := (Nat.le_mul_of_pos_right _ hN).trans (Nat.le_add_left _ _)
      have hbig : u ≡ G c [MOD N] := modEq_add_mul_right _ _ _
      have hsmall : F c ≡ u [MOD ℓ^k] :=
        hc.trans (hbig.of_dvd (Nat.pow_dvd_pow ℓ (Nat.le_succ _))).symm
      obtain ⟨e,he⟩ := (Nat.modEq_iff_dvd' hu).mp hsmall
      have huo : u = F c+e*ℓ^k := by rw [mul_comm e]; omega
      obtain ⟨t,ht⟩ := exists_linear_modEq 0 d e ℓ hℓ hcop
      have ht' : d*t ≡ e [MOD ℓ] := by simpa only [zero_add,mul_comm t d] using ht
      have hc' : (d*t)*ℓ^k ≡ e*ℓ^k [MOD ℓ^(k+1)] := by
        simpa only [pow_succ,mul_comm ℓ (ℓ^k)] using ht'.mul_right' (ℓ^k)
      rw [huo] at hbig
      exact ⟨c+t*ℓ^k,(hF c t k).trans ((hc'.add_left (F c)).trans (hbig.trans (hG c t k).symm))⟩
  intro k
  obtain ⟨c,hc⟩ := hsol k
  let a := c % ℓ^k
  let b := c / ℓ^k
  have hab : c = a+b*ℓ^k := by
    rw [mul_comm b]
    exact (Nat.mod_add_div c (ℓ^k)).symm
  have hdvd : ℓ^k ∣ ℓ^(k+1) := Nat.pow_dvd_pow _ (Nat.le_succ _)
  have hf : F c ≡ F a [MOD ℓ^k] := by
    rw [hab]
    exact ((hF a b k).of_dvd hdvd).trans (modEq_add_mul_right _ _ _)
  have hg : G c ≡ G a [MOD ℓ^k] := by rw [hab]; exact (hG a b k).of_dvd hdvd
  exact ⟨a,Nat.mod_lt _ (pow_pos hℓ _),hf.symm.trans (hc.trans hg)⟩

private theorem exists_matching_nonmultiple_product {ℓ : ℕ} (hℓ : ℓ.Prime)
    {e : ℕ} (he : 0 < e) (D z f : ℕ) :
    ∃ y < ℓ^f, (y+1)*nonmultipleFactorProduct ℓ e D y ≡
      z*(1+y*ℓ^e)*nonmultipleFactorProduct ℓ e D 0 [MOD ℓ^f] := by
  let U := nonmultipleFactorProduct ℓ e D
  let P := ℓ^e
  let F := fun y => (y+1)*U y
  let G := fun y => z*(1+y*P)*U 0
  have hU₁ (y : ℕ) : U y ≡ U 0 [MOD ℓ] := by
    simpa only [mul_one] using nonmultipleFactorProduct_modEq (e := e) (D := D) hℓ
      (show y ≡ 0 [MOD 1] by simp [Nat.ModEq,Nat.mod_one])
  apply exists_bounded_modEq_of_unit_digit_step ℓ (U 0) hℓ.pos
    (nonmultipleFactorProduct_coprime hℓ e D) F G _ _ f
  · intro c t k
    have hu : U (c+t*ℓ^k) ≡ U c [MOD ℓ^(k+1)] := by
      simpa only [pow_succ,mul_comm ℓ (ℓ^k)] using
        nonmultipleFactorProduct_modEq (e := e) (D := D) hℓ (modEq_add_mul_right c t (ℓ^k))
    have hh : (t*ℓ^k)*U c ≡ (U 0*t)*ℓ^k [MOD ℓ^(k+1)] := by
      have ht := ((hU₁ c).mul_left' (ℓ^k)).mul_left t
      rw [← pow_succ] at ht
      calc
        _ = t*(ℓ^k*U c) := by ring
        _ ≡ t*(ℓ^k*U 0) [MOD ℓ^(k+1)] := ht
        _ = _ := by ring
    calc
      F (c+t*ℓ^k) ≡ (c+t*ℓ^k+1)*U c [MOD ℓ^(k+1)] := hu.mul_left _
      _ = F c+(t*ℓ^k)*U c := by dsimp [F]; ring
      _ ≡ F c+(U 0*t)*ℓ^k [MOD ℓ^(k+1)] := hh.add_left _
  · intro c t k
    obtain ⟨a,ha⟩ : ℓ ∣ P := dvd_pow_self _ he.ne'
    have hh : (c+t*ℓ^k)*P ≡ c*P [MOD ℓ^(k+1)] := by
      rw [show (c+t*ℓ^k)*P = c*P+(t*a)*ℓ^(k+1) by rw [ha,pow_succ]; ring]
      exact modEq_add_mul_right _ _ _
    exact ((hh.add_left 1).mul_left z).mul_right _

private theorem exists_parameter_for_rectangular_shift_local {ℓ e D f K : ℕ}
    (hℓ : ℓ.Prime) (he : 0 < e) (hD₀ : D.Coprime ℓ)
    (hK : f+(ℓ^f).factorial.factorization ℓ ≤ K) (hD : D ≡ 1 [MOD ℓ^K]) (z : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c ≡ c₀ [MOD ℓ^(f+D.factorial.factorization ℓ)] →
      ((c+1)*(D*ℓ^e)).choose (D*ℓ^e) ≡ z*(c*(D*ℓ^e)+1) [MOD ℓ^f] := by
  let P := ℓ^e
  let L := f+D.factorial.factorization ℓ
  let U := nonmultipleFactorProduct ℓ e D
  obtain ⟨y, hy, hphase⟩ := exists_matching_nonmultiple_product hℓ he D z f
  have hK' : f+y.factorial.factorization ℓ ≤ K := by
    apply le_trans _ hK
    exact Nat.add_le_add_left
      ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_dvd_factorial hy.le) ℓ) f
  have hchoose : (D+y).choose D ≡ y+1 [MOD ℓ^f] :=
    choose_near_one hℓ hK' hD
  obtain ⟨c₀,hc₀⟩ := exists_linear_modEq 0 D y (ℓ^L) (pow_pos hℓ.pos _) (hD₀.pow_right _)
  refine ⟨c₀, fun c hc => ?_⟩
  let v := c*D
  have hv : v ≡ y [MOD ℓ^L] := (hc.mul_right D).trans (by simpa only [zero_add] using hc₀)
  have hbin : (D+v).choose D ≡ y+1 [MOD ℓ^f] :=
    (choose_of_high_congruence hℓ (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hv.add_left D)).trans hchoose
  have hv' : v ≡ y [MOD ℓ^f] := hv.of_dvd (Nat.pow_dvd_pow _ (Nat.le_add_right _ _))
  have hU : U v ≡ U y [MOD ℓ^f] := (nonmultipleFactorProduct_modEq hℓ hv').of_dvd (dvd_mul_left _ _)
  have hright : z*(1+y*P)*U 0 ≡ z*(1+v*P)*U 0 [MOD ℓ^f] :=
    (((hv'.symm.mul_right P).add_left 1).mul_left z).mul_right _
  have h := ((hbin.mul hU).trans hphase).trans hright
  rw [← choose_split_at_multiples hℓ e D v] at h
  have h' := h.cancel_right_of_coprime ((nonmultipleFactorProduct_coprime hℓ e D).symm.pow_left f)
  have htop : (D+v)*P = (c+1)*(D*P) := by dsimp only [v]; ring
  have hright' : 1+v*P = c*(D*P)+1 := by dsimp only [v]; ring
  rw [htop,hright'] at h'
  exact h'

private theorem modEq_of_pairwise_coprime_product {ι : Type*} (S : Finset ι)
    (m : ι → ℕ) (a b : ℕ) (hcop : Set.Pairwise (↑S : Set ι) (fun p q => (m p).Coprime (m q)))
    (h : ∀ i ∈ S, a ≡ b [MOD m i]) : a ≡ b [MOD ∏ i ∈ S, m i] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.modEq_one]
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have hcop' : (m p).Coprime (∏ q ∈ S, m q) :=
      Nat.coprime_prod_right_iff.mpr (fun q hq => hcop (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hq) (fun h => hp (h ▸ hq)))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop').mp
      ⟨h p (Finset.mem_insert_self _ _), ih
        (fun _ hx _ hy hn => hcop (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hn)
        (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

-- The additional factor 2 supplies a prime divisor even when M = 1.
private theorem exists_rectangular_shift_controlling_modulus
    (M z B : ℕ) (hM : 0 < M) :
    ∃ N c : ℕ, 3 ≤ N ∧ 0 < c ∧
      let p := c*N+1
      p.Prime ∧ B < p ∧ M.Coprime p ∧
        ((c+1)*N).choose N ≡ z*p [MOD M] := by
  classical
  let T := 2*M
  have hT : 0 < T := by dsimp [T]; positivity
  let S := T.primeFactors
  let f := T.factorization
  let K (ℓ : ℕ) := f ℓ+(ℓ^(f ℓ)).factorial.factorization ℓ
  let E := 2*(∏ ℓ ∈ S, (ℓ^(K ℓ)).totient)
  let N := ∏ ℓ ∈ S, ℓ^E
  let D (ℓ : ℕ) := ∏ q ∈ S.erase ℓ, q^E
  have hprime (ℓ : ℕ) (h : ℓ ∈ S) : ℓ.Prime := Nat.prime_of_mem_primeFactors h
  have hpair (ℓ q : ℕ) (hℓ : ℓ ∈ S) (hq : q ∈ S) (hne : ℓ ≠ q) : ℓ.Coprime q :=
    (hprime ℓ hℓ).coprime_iff_not_dvd.mpr (fun h =>
      ((Nat.dvd_prime (hprime q hq)).mp h).elim (hprime ℓ hℓ).ne_one hne)
  have hE : 2 ≤ E := by
    have he : 0 < ∏ ℓ ∈ S, (ℓ^(K ℓ)).totient :=
      Finset.prod_pos (fun ℓ hℓ => Nat.totient_pos.mpr (pow_pos (hprime ℓ hℓ).pos _))
    exact Nat.le_mul_of_pos_right _ he
  have hN : 0 < N := Finset.prod_pos (fun ℓ hℓ => pow_pos (hprime ℓ hℓ).pos _)
  have hNdecomp (ℓ : ℕ) (hℓ : ℓ ∈ S) : N = D ℓ * ℓ^E :=
    (Finset.prod_erase_mul S (fun q => q^E) hℓ).symm
  have hℓN (ℓ : ℕ) (hℓ : ℓ ∈ S) : ℓ ∣ N :=
    (dvd_pow_self _ (by omega : E ≠ 0)).trans (Finset.dvd_prod_of_mem (fun q => q^E) hℓ)
  have h2S : 2 ∈ S := Nat.prime_two.mem_primeFactors (dvd_mul_right _ _) hT.ne'
  have hN₄ : 4 ≤ N :=
    (show 4 ≤ 2^E from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hE).trans
      (Nat.le_of_dvd hN (Finset.dvd_prod_of_mem (fun q => q^E) h2S))
  have hDunit (ℓ : ℕ) (hℓ : ℓ ∈ S) : (D ℓ).Coprime ℓ :=
    Nat.coprime_prod_left_iff.mpr fun q hq =>
      ((hpair ℓ q hℓ (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm).symm).pow_left E
  have hDmod (ℓ : ℕ) (hℓ : ℓ ∈ S) : D ℓ ≡ 1 [MOD ℓ^(K ℓ)] := by
    apply Nat.ModEq.prod_one
    intro q hq
    have h := Nat.ModEq.pow_totient (((hpair ℓ q hℓ (Finset.mem_of_mem_erase hq)
      (Finset.ne_of_mem_erase hq).symm).pow_left (K ℓ)).symm)
    have hdvd : (ℓ^(K ℓ)).totient ∣ E :=
      (Finset.dvd_prod_of_mem (fun q => (q^(K q)).totient) hℓ).trans (dvd_mul_left _ _)
    obtain ⟨k,hk⟩ := hdvd
    rw [hk,pow_mul]
    exact (h.pow k).trans (by rw [one_pow])
  let L (ℓ : ℕ) := ℓ^(f ℓ+(D ℓ).factorial.factorization ℓ)
  have hlocal : ∀ ℓ ∈ S, ∃ a : ℕ, ∀ c : ℕ, c ≡ a [MOD L ℓ] →
      ((c+1)*N).choose N ≡ z*(c*N+1) [MOD ℓ^(f ℓ)] := by
    intro ℓ hℓ
    rw [hNdecomp ℓ hℓ]
    exact exists_parameter_for_rectangular_shift_local (hprime ℓ hℓ)
      (by omega : 0 < E) (hDunit ℓ hℓ) le_rfl (hDmod ℓ hℓ) z
  choose a ha using hlocal
  let a₀ (ℓ : ℕ) := if h : ℓ ∈ S then a ℓ h else 0
  have hL (ℓ : ℕ) (hℓ : ℓ ∈ S) : 0 < L ℓ := pow_pos (hprime ℓ hℓ).pos _
  have hLpair : Set.Pairwise (↑S : Set ℕ) (fun ℓ q => (L ℓ).Coprime (L q)) :=
    fun ℓ hℓ q hq hn => ((hpair ℓ q hℓ hq hn).pow_left _).pow_right _
  let crt := Nat.chineseRemainderOfFinset a₀ L S (fun ℓ hℓ => (hL ℓ hℓ).ne') hLpair
  let Q := ∏ ℓ ∈ S, L ℓ
  have hQ : 0 < Q := Finset.prod_pos (fun ℓ hℓ => hL ℓ hℓ)
  let b := crt.val*N+1
  have hbN : b.Coprime N := by dsimp [b]; rw [add_comm]; exact (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left _)
  have hbQ : b.Coprime Q :=
    Nat.coprime_prod_right_iff.mpr (fun ℓ hℓ => (hbN.coprime_dvd_right (hℓN ℓ hℓ)).pow_right _)
  obtain ⟨p,hpbig,hp,hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max (max B M) b) (Nat.mul_pos hN hQ).ne' (Nat.coprime_mul_iff_right.mpr ⟨hbN,hbQ⟩)
  have hpB : B < p := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hpbig)
  have hpM : M < p := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hpbig)
  have hbp : b < p := (le_max_right _ _).trans_lt hpbig
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hbp.le).mp hpmod.symm
  have htpos : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at ht
    omega
  let c := crt.val+t*Q
  have hc : 0 < c := Nat.add_pos_right _ (Nat.mul_pos htpos hQ)
  have hpEq : p = c*N+1 := by
    have he : p = b+(N*Q)*t := by omega
    rw [he]
    dsimp only [b,c]
    ring
  have hMp : M.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hpM) (Nat.le_of_dvd hM h))).symm
  have hh : ((c+1)*N).choose N ≡ z*(c*N+1) [MOD T] := by
    rw [Nat.prod_primeFactors_pow_factorization hT.ne']
    apply modEq_of_pairwise_coprime_product S (fun ℓ => ℓ^(f ℓ)) _ _
    · exact fun ℓ hℓ q hq hn => ((hpair ℓ q hℓ hq hn).pow_left _).pow_right _
    · intro ℓ hℓ
      have he : c ≡ crt.val [MOD L ℓ] :=
        (modEq_add_mul_right _ _ _).of_dvd (Finset.dvd_prod_of_mem L hℓ)
      have hh := he.trans (crt.property ℓ hℓ)
      rw [show a₀ ℓ = a ℓ hℓ by simp only [a₀,dif_pos hℓ]] at hh
      exact ha ℓ hℓ c hh
  refine ⟨N,c,by omega,hc,?_,?_,?_,?_⟩
  · rwa [← hpEq]
  · rwa [← hpEq]
  · rwa [← hpEq]
  · exact hh.of_dvd (dvd_mul_left _ _)

/-- Every residue class contains a seeded complete refinement. The parent
modulus and the prime arity can both be made arbitrarily large. -/
theorem exists_seeded_prime_refinement_in_class {M : ℕ} (hM : 0 < M) (z P B : ℕ) :
    ∃ p > P, p.Prime ∧ ∃ m > B, M ∣ m ∧ ∃ r : ℕ, r ≡ z [MOD M] ∧
      ∃ μ : YoungDiagram, RowProgressionSeed μ m r ∧
        ∀ i : Fin p, ∃ ν : YoungDiagram, ∃ q : ℕ, q ∣ p*m ∧ ¬q ∣ m ∧
          RowProgressionSeed ν q (r+m*i.val) := by
  obtain ⟨N,c,hN,hc,hp,hpP,hMp,hclass⟩ := exists_rectangular_shift_controlling_modulus M z P hM
  let p := c*N+1
  let a := N-1
  let W := (a+(p-1)).choose (p-1)
  let d := W/p
  let r := (c+1)*d
  have ha : a+1 = N := Nat.sub_add_cancel (by omega)
  have hpc : p = c*(a+1)+1 := by rw [ha]
  have hpa : a < p := by
    have h := Nat.le_mul_of_pos_left N hc
    dsimp only [p,a]
    omega
  have hpW : p ∣ W := hp.dvd_choose (by omega : p-1 < p)
    (by change a+(p-1)-(p-1) < p; rwa [Nat.add_sub_cancel])
    (by change p ≤ a+(p-1); dsimp only [a]; omega)
  have hWd : p*d = W := Nat.mul_div_cancel' hpW
  have hsum : (c+1)*N-1 = a+(p-1) := by
    dsimp only [a,p]
    rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
    omega
  have hbin : ((c+1)*N).choose N = p*r := by
    rw [Nat.choose_mul_right (by omega : N ≠ 0), hsum, ← show a = N-1 from rfl, Nat.choose_symm_add]
    change (c+1)*W = p*((c+1)*d)
    rw [← hWd]
    ring
  change ((c+1)*N).choose N ≡ z*p [MOD M] at hclass
  rw [hbin, mul_comm p r] at hclass
  have hr : r ≡ z [MOD M] := hclass.cancel_right_of_coprime hMp
  obtain ⟨m,hm,hmM,bP,hseed,hlifts⟩ :=
    exists_rectangular_complete_prime_refinement_of_width hp (by dsimp [a]; omega) hc hpc M B hM hMp
  exact ⟨p,hpP,hp,m,hm,hmM,r,hr,_,hseed,hlifts⟩

/-- In particular, a class modulo a prime contains seeded refinements with
arbitrarily large parent modulus and prime arity. -/
theorem exists_seeded_prime_refinement_in_prime_class {ℓ : ℕ} (hℓ : ℓ.Prime)
    (z P B : ℕ) :
    ∃ p > P, p.Prime ∧ ∃ m > B, ℓ ∣ m ∧ ∃ r : ℕ, r ≡ z [MOD ℓ] ∧
      ∃ μ : YoungDiagram, RowProgressionSeed μ m r ∧
        ∀ i : Fin p, ∃ ν : YoungDiagram, ∃ q : ℕ, q ∣ p*m ∧ ¬q ∣ m ∧
          RowProgressionSeed ν q (r+m*i.val) :=
  exists_seeded_prime_refinement_in_class hℓ.pos z P B

private theorem exists_coprime_factor_with_supported_complement (n W : ℕ) (hn : 0 < n) :
    ∃ d a : ℕ, n = d*a ∧ a.Coprime W ∧ ∀ q : ℕ, q.Prime → q ∣ d → q ∣ W := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n.Coprime W
    · exact ⟨1,n,by simp,h,fun q hq hq₁ => False.elim (hq.not_dvd_one hq₁)⟩
    · obtain ⟨q,hq,hqn,hqW⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      obtain ⟨n',hn'⟩ := hqn
      have hn'pos : 0 < n' := Nat.pos_of_mul_pos_left (hn' ▸ hn)
      have hn'lt : n' < n := by rw [hn']; simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hn'pos
      obtain ⟨d,a,ha,hcop,hpd⟩ := ih n' hn'lt hn'pos
      exact ⟨q*d,a,by rw [hn',ha,mul_assoc],hcop,fun l hl hd =>
        (hl.dvd_mul.mp hd).elim (fun h => ((Nat.dvd_prime hq).mp h).elim
          (fun h => False.elim (hl.ne_one h)) (fun h => h ▸ hqW)) (hpd l hl)⟩

private theorem coprime_of_modEq_right {a b m : ℕ} (h : a ≡ b [MOD m])
    (hb : b.Coprime m) : a.Coprime m := by
  by_contra hn
  obtain ⟨q,hq,ha,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hqb := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hm).symm.trans (Nat.modEq_zero_iff_dvd.mpr ha))
  exact hq.not_dvd_one (hb.gcd_eq_one ▸ Nat.dvd_gcd hqb hm)

private theorem exists_unit_transposed_arm_split_parameters {p X U v C : ℕ}
    (hp : p.Prime) (hX : 0 < X) (hpX : p ∣ X) (hU : U.Coprime (p*X))
    (hv : 0 < v) (hpv : p.Coprime v) (hC : (p*U)*v < (p*X)*C) (M B : ℕ) (hM : 0 < M)
    (havoid : ∀ q : ℕ, q.Prime → q ∣ p*X → q ∣ M → ¬q ∣ v) :
    let W := p*X
    let u := p*U
    ∃ t : ℕ, let m := v+W*t
      let r := C+u*t
      B < m ∧ r.Coprime m ∧ m.Coprime M ∧ ∀ i : Fin p, ∃ b : ℕ, let q := u+W*b
        q ∣ p*m ∧ ¬q ∣ m ∧ C+v*b ≡ r+m*i.val [MOD q] := by
  classical
  dsimp only
  let W := p*X
  let u := p*U
  have hW : 0 < W := Nat.mul_pos hp.pos hX
  have hpW : p ∣ W := dvd_mul_right _ _
  let K := W*C-u*v
  have hK : 0 < K := Nat.sub_pos_of_lt hC
  let S := W.primeFactors.filter (fun q => q ∣ v)
  have hlocal : ∀ q ∈ S, ∃ t : ℕ, C+u*t ≡ 1 [MOD q] := by
    intro q hq
    have hqP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hqW := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hqv := (Finset.mem_filter.mp hq).2
    have hqu : ¬q ∣ u := by
      intro hh
      rcases hqP.dvd_mul.mp hh with hqp | hqU
      · rcases (Nat.dvd_prime hp).mp hqp with h | rfl
        · exact hqP.ne_one h
        · exact hp.coprime_iff_not_dvd.mp hpv hqv
      · exact hqP.not_dvd_one (hU.gcd_eq_one ▸ Nat.dvd_gcd hqU hqW)
    obtain ⟨t,ht⟩ := exists_linear_modEq C u 1 q hqP.pos (hqP.coprime_iff_not_dvd.mpr hqu).symm
    exact ⟨t,by rwa [mul_comm]⟩
  choose tloc htloc using hlocal
  let seed (q : ℕ) := if hq : q ∈ S then tloc q hq else 0
  have hSprime (q : ℕ) (hq : q ∈ S) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  let crt := Nat.chineseRemainderOfFinset seed id S (fun q hq => (hSprime q hq).ne_zero)
    (fun q hq r hr hne => (hSprime q hq).coprime_iff_not_dvd.mpr
      (fun hh => ((Nat.dvd_prime (hSprime r hr)).mp hh).elim (hSprime q hq).ne_one hne))
  let t₀ := crt.val
  have ht₀ (q : ℕ) (hq : q ∈ S) : C+u*t₀ ≡ 1 [MOD q] := by
    have ht := crt.property q hq
    change t₀ ≡ seed q [MOD q] at ht
    rw [show seed q = tloc q hq by simp only [seed,dif_pos hq]] at ht
    exact ((ht.mul_left u).add_left C).trans (htloc q hq)
  obtain ⟨d,m₀,hm₀,hm₀cop,hdq⟩ :=
    exists_coprime_factor_with_supported_complement (v+W*t₀) W (by omega)
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hm₀ ▸ (by omega : 0 < v+W*t₀))
  have hdp : d.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr fun h => ?_).symm
    have hzero : v+W*t₀ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
      (h.trans ⟨m₀,hm₀⟩)
    have hbase : v+W*t₀ ≡ v [MOD p] := by
      rw [mul_comm W t₀]
      exact (modEq_add_mul_right _ _ _).of_dvd hpW
    exact hp.coprime_iff_not_dvd.mp hpv (Nat.modEq_zero_iff_dvd.mp (hbase.symm.trans hzero))
  have hKM : 0 < K*M := Nat.mul_pos hK hM
  let A := ∏ q ∈ (K*M).primeFactors.filter (fun q => ¬q ∣ W), q
  have hA : 0 < A := Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp hq).1).pos)
  have hAW : A.Coprime W := Nat.coprime_prod_left_iff.mpr (fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).coprime_iff_not_dvd.mpr
      (Finset.mem_filter.mp hq).2)
  let L (i : Fin p) := U+X*i.val
  have hWL (i : Fin p) : (L i).Coprime W := by
    have hXcop : (L i).Coprime X := by
      dsimp [L]
      rw [Nat.coprime_add_mul_left_left]
      exact hU.coprime_dvd_right (dvd_mul_left _ _)
    exact Nat.coprime_mul_iff_right.mpr ⟨hXcop.coprime_dvd_right hpX,hXcop⟩
  have hgi : ∀ i : Fin p, ∃ g : ℕ, 0 < g ∧ g.Coprime W ∧ g.Coprime A ∧
      (L i)*g ≡ m₀ [MOD W] := by
    intro i
    obtain ⟨k,hk⟩ := exists_linear_modEq (L i) (L i*A) m₀ W hW
      (Nat.coprime_mul_iff_left.mpr ⟨hWL i,hAW⟩)
    let g := 1+k*A
    have he : L i*g ≡ m₀ [MOD W] := by
      rw [show L i*g = L i+k*(L i*A) by dsimp only [g]; ring]
      exact hk
    have hgW : g.Coprime W :=
      (Nat.coprime_mul_iff_left.mp (coprime_of_modEq_right he hm₀cop)).2
    have hgA : g.Coprime A := (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left _)
    exact ⟨g,by dsimp only [g]; omega,hgW,hgA,he⟩
  choose g hg₀ hgW hgA hgphase using hgi
  let G := ∏ i : Fin p, g i
  have hG : 0 < G := Finset.prod_pos (fun i _ => hg₀ i)
  have hGW : G.Coprime W := Nat.coprime_prod_left_iff.mpr (fun i _ => hgW i)
  have hGA : G.Coprime A := Nat.coprime_prod_left_iff.mpr (fun i _ => hgA i)
  let z := Nat.chineseRemainder hGA 0 1
  have hmodulus : 0 < G*A := Nat.mul_pos hG hA
  obtain ⟨j,hj⟩ := exists_linear_modEq m₀ W z.val (G*A) hmodulus
    (Nat.coprime_mul_iff_right.mpr ⟨hGW.symm,hAW.symm⟩)
  let k := j+(G*(u+1)+B+1)*(G*A)
  have hk : G*(u+1)+B+1 ≤ k :=
    (Nat.le_mul_of_pos_right _ hmodulus).trans (Nat.le_add_left _ _)
  let m₁ := m₀+W*k
  have hm₁W : m₁ ≡ m₀ [MOD W] := by
    rw [show m₁ = m₀+k*W by dsimp [m₁]; ring]
    exact modEq_add_mul_right _ _ _
  have hm₁ : m₁ ≡ z.val [MOD G*A] := by
    rw [show m₁ = (m₀+j*W)+((G*(u+1)+B+1)*W)*(G*A) by dsimp [m₁,k]; ring]
    exact (modEq_add_mul_right _ _ _).trans hj
  have hm₁G : G ∣ m₁ := Nat.modEq_zero_iff_dvd.mp ((hm₁.of_mul_right _).trans z.property.1)
  have hm₁A : m₁ ≡ 1 [MOD A] := (hm₁.of_mul_left _).trans z.property.2
  have hm₁large : G*(u+1)+B+1 ≤ m₁ :=
    hk.trans ((Nat.le_mul_of_pos_left _ hW).trans (Nat.le_add_left _ _))
  let t := t₀+d*k
  let m := v+W*t
  let r := C+u*t
  have hm : m = d*m₁ := by
    dsimp only [m,t,m₁]
    calc
      _ = (v+W*t₀)+d*(W*k) := by ring
      _ = _ := by rw [hm₀]; ring
  have hmB : B < m := (by omega : B < m₁).trans_le (hm ▸ Nat.le_mul_of_pos_left _ hd)
  have hdiv_v {q : ℕ} (hqW : q ∣ W) (hqm : q ∣ m) : q ∣ v := by
    have he := Nat.dvd_sub hqm (hqW.trans (dvd_mul_right W t))
    simpa only [m,Nat.add_sub_cancel] using he
  have hnot_m {q : ℕ} (hq : q.Prime) (hqW : ¬q ∣ W) (hqKM : q ∣ K*M) : ¬q ∣ m := by
    intro hqm
    have hqA : q ∣ A := Finset.dvd_prod_of_mem id
      (Finset.mem_filter.mpr ⟨hq.mem_primeFactors hqKM hKM.ne',hqW⟩)
    have hqd := (hq.dvd_mul.mp (hm ▸ hqm)).resolve_left (fun hh => hqW (hdq q hq hh))
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      (((hm₁A.of_dvd hqA).symm).trans (Nat.modEq_zero_iff_dvd.mpr hqd)))
  have hmM : m.Coprime M := by
    by_contra hn
    obtain ⟨q,hq,hqm,hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    by_cases hqW : q ∣ W
    · exact havoid q hq hqW hqM (hdiv_v hqW hqm)
    · exact hnot_m hq hqW (hqM.trans (dvd_mul_left _ _)) hqm
  have hrcop : r.Coprime m := by
    by_contra hn
    obtain ⟨q,hq,hqr,hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have heq : W*r-u*m = K := by
      have he : W*r+u*v = W*C+u*m := by dsimp [r,m]; ring
      dsimp [K]
      omega
    have hqK : q ∣ K := heq ▸ Nat.dvd_sub (hqr.trans (dvd_mul_left _ _)) (hqm.trans (dvd_mul_left _ _))
    by_cases hqW : q ∣ W
    · have hqv : q ∣ v := hdiv_v hqW hqm
      have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq.mem_primeFactors hqW hW.ne',hqv⟩
      have hqd : q ∣ d := by
        have he : q ∣ d*m₀ := hm₀ ▸ Nat.dvd_add hqv (hqW.trans (dvd_mul_right W t₀))
        exact (hq.dvd_mul.mp he).resolve_right (fun hh =>
          hq.not_dvd_one (hm₀cop.gcd_eq_one ▸ Nat.dvd_gcd hh hqW))
      have he : r ≡ 1 [MOD q] := by
        rw [show r = (C+u*t₀)+(u*k)*d by dsimp [r,t]; ring]
        exact ((modEq_add_mul_right (C+u*t₀) (u*k) d).of_dvd hqd).trans (ht₀ q hqS)
      exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
        (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqr)))
    · exact hnot_m hq hqW (hqK.trans (dvd_mul_right _ _)) hqm
  refine ⟨t,hmB,hrcop,hmM,?_⟩
  intro i
  let g' := d*g i
  have hdiv : g i ∣ m₁ := (Finset.dvd_prod_of_mem g (Finset.mem_univ i)).trans hm₁G
  obtain ⟨a,ha⟩ := hdiv
  let q := p*a
  have hpma : p*m = g'*q := by rw [hm,ha]; dsimp [g',q]; ring
  have hgp : g'.Coprime p := Nat.coprime_mul_iff_left.mpr ⟨hdp,(hgW i).coprime_dvd_right hpW⟩
  have hqnew : ¬q ∣ m := by
    rintro ⟨x,hx⟩
    have hqpos : 0 < q := by
      have hmpos : 0 < m := by omega
      have he : 0 < g'*q := hpma ▸ Nat.mul_pos hp.pos hmpos
      exact Nat.pos_of_mul_pos_left he
    have he : (p*x)*q = g'*q := by rw [← hpma,hx]; ring
    have hg : p ∣ g' := ⟨x,(Nat.eq_of_mul_eq_mul_right hqpos he).symm⟩
    exact hp.coprime_iff_not_dvd.mp hgp.symm hg
  have hqge : u ≤ q := by
    have hgi : g i ≤ G := Nat.le_of_dvd hG (Finset.dvd_prod_of_mem g (Finset.mem_univ i))
    have hh : u*(g i) ≤ a*(g i) := by rw [mul_comm a,← ha]; nlinarith only [hgi,hm₁large]
    exact (Nat.le_of_mul_le_mul_right hh (hg₀ i)).trans (Nat.le_mul_of_pos_left _ hp.pos)
  have hUa : U ≡ a [MOD X] := by
    have hphase : L i*g i ≡ m₁ [MOD W] := (hgphase i).trans hm₁W.symm
    have he := hphase.of_dvd (by exact dvd_mul_left X p)
    have hLi : L i ≡ U [MOD X] := by dsimp only [L]; rw [mul_comm X]; exact modEq_add_mul_right _ _ _
    have hm0 := (hLi.mul_right (g i)).symm.trans he
    rw [ha,mul_comm (g i) a] at hm0
    exact Nat.ModEq.cancel_right_of_coprime ((hgW i).coprime_dvd_right (dvd_mul_left X p)).symm hm0
  have huq : u ≡ q [MOD W] := hUa.mul_left' p
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hqge).mp huq
  have hq : q = u+W*b := by omega
  have hphase : L i*g' ≡ v [MOD W] := by
    have hm0 : d*m₀ ≡ v [MOD W] := by
      rw [← hm₀,mul_comm W t₀]
      exact modEq_add_mul_right _ _ _
    rw [show L i*g' = d*(L i*g i) by dsimp [g']; ring]
    exact ((hgphase i).mul_left d).trans hm0
  have heq : W*(r+m*i.val)+v*q = W*(C+v*b)+(L i*g')*q := by
    calc
      _ = W*(C+v*b)+(u+W*i.val)*m := by dsimp only [r]; rw [hq]; dsimp [m]; ring
      _ = _ := by
        rw [show u+W*i.val = p*L i by dsimp [u,W,L]; ring,
          show p*L i*m = L i*(p*m) by ring, hpma]
        ring
  have hmatch : C+v*b ≡ r+m*i.val [MOD q] := by
    apply Nat.ModEq.mul_left_cancel' hW.ne'
    apply Nat.ModEq.add_right_cancel' (v*q)
    rw [heq]
    exact ((hphase.mul_right' q).add_left _).symm
  exact ⟨b,hq ▸ (show q ∣ p*m from ⟨g',hpma.trans (mul_comm _ _)⟩),
    hq ▸ hqnew,hq ▸ hmatch⟩


private theorem choose_add_prime_power_modEq_one {p : ℕ} (hp : p.Prime) (w k e : ℕ)
    (hw : w < p^k) : (w+p^(k+e)).choose w ≡ 1 [MOD p^(e+1)] := by
  let H := p^(k+e)
  let s (i : ℕ) := p^((i+1).factorization p)
  let U (i : ℕ) := (i+1)/s i
  let S := ∏ i ∈ Finset.range w, s i
  let D := ∏ i ∈ Finset.range w, U i
  have hS : 0 < S := Finset.prod_pos fun i hi => pow_pos hp.pos _
  have hfac : w.factorial = S*D := by
    rw [Nat.factorial_eq_prod_range_add_one]
    dsimp only [S,D]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact (Nat.mul_div_cancel' (Nat.ordProj_dvd (i+1) p)).symm
  have hH (i : ℕ) (hi : i ∈ Finset.range w) : s i ∣ H ∧ p^(e+1) ∣ H/s i := by
    have hi₁ : i+1 < p^k := (Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans_lt hw
    have hv : (i+1).factorization p < k := by
      apply lt_of_not_ge
      intro h
      exact (not_le_of_gt hi₁) (Nat.le_of_dvd (by omega)
        ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h))
    have h := Nat.pow_dvd_pow p (show (i+1).factorization p ≤ k+e by omega)
    refine ⟨h,?_⟩
    rw [show H = s i*p^(k+e-(i+1).factorization p) by
      dsimp [H,s]; rw [← pow_add, Nat.add_sub_of_le (by omega)], Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    exact Nat.pow_dvd_pow _ (by omega)
  have hnum : (H+1).ascFactorial w = S*∏ i ∈ Finset.range w, (H/s i+U i) := by
    rw [Nat.ascFactorial_eq_prod_range]
    dsimp only [S]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.mul_add,Nat.mul_div_cancel' (hH i hi).1]
    change H+1+i = H+s i*((i+1)/s i)
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd (i+1) p),add_assoc,add_comm 1 i]
  have hchoose := Nat.ascFactorial_eq_factorial_mul_choose H w
  rw [hnum,hfac,mul_assoc] at hchoose
  have heq := Nat.eq_of_mul_eq_mul_left hS hchoose
  have hmod : (∏ i ∈ Finset.range w, (H/s i+U i)) ≡ D [MOD p^(e+1)] := by
    apply Nat.ModEq.prod
    intro i hi
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (hH i hi).2).add_right (U i)
  have hD : p.Coprime D := Nat.coprime_prod_right_iff.mpr (fun i _ =>
    Nat.coprime_ordCompl hp (Nat.succ_ne_zero i))
  rw [heq,add_comm H w] at hmod
  have hh : D*(w+H).choose w ≡ D*1 [MOD p^(e+1)] := by rwa [mul_one]
  exact Nat.ModEq.cancel_left_of_coprime (hD.pow_left _) hh


private theorem square_dvd_choose_of_not_dvd {p e n j : ℕ} (hp : p.Prime)
    (hn : p^(e+1) ∣ n) (hj : ¬p^e ∣ j) : p^2 ∣ n.choose j := by
  by_cases hc : n.choose j = 0
  · simp [hc]
  have hj0 : j ≠ 0 := by rintro rfl; exact hj (dvd_zero _)
  have hjn : j ≤ n := Nat.le_of_not_gt fun h => hc (Nat.choose_eq_zero_of_lt h)
  have hn0 : n ≠ 0 := by omega
  have h := Nat.add_one_mul_choose_eq (n-1) (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
  have hdiv : p^(e+1) ∣ n.choose j*j := h ▸ hn.mul_right _
  have hf := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hc hj0)).mp hdiv
  rw [Nat.factorization_mul hc hj0, Finsupp.add_apply] at hf
  have hj' : j.factorization p < e := Nat.lt_of_not_ge fun h' =>
    hj ((hp.pow_dvd_iff_le_factorization hj0).mpr h')
  exact (hp.pow_dvd_iff_le_factorization hc).mpr (by omega)

private theorem choose_mul_prime_pow_mod_square {p : ℕ} (hp : p.Prime) (b c e : ℕ)
    (hc : c ≤ b) :
    (b*p^(e+1)).choose (c*p^(e+1)) ≡ (b*p).choose (c*p) [MOD p^2] := by
  let D := c*p
  let y := (b-c)*p
  have hy : y ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hU := nonmultipleFactorProduct_modEq (e := e) (D := D) hp hy
  rw [← pow_two] at hU
  have h := choose_split_at_multiples hp e D y
  have hDy : D+y = b*p := by dsimp [D,y]; rw [← Nat.add_mul, Nat.add_sub_of_le hc]
  rw [hDy] at h
  simp only [pow_succ' p e, ← mul_assoc]
  apply Nat.ModEq.cancel_right_of_coprime ((nonmultipleFactorProduct_coprime hp e D).symm.pow_left 2)
  change _ * _ ≡ (b*p).choose D * _ [MOD p^2]
  rw [h]
  exact hU.mul_left _

private theorem choose_sparse_block_mod_square {p : ℕ} (hp : p.Prime)
    {n k b c e : ℕ} (hkn : k ≤ n) (hn : n < p^e) (hc : c ≤ b) :
    (n+b*p^(e+1)).choose (k+c*p^(e+1)) ≡ n.choose k * (b*p).choose (c*p) [MOD p^2] := by
  refine Nat.ModEq.trans ?_ ((choose_mul_prime_pow_mod_square hp b c e hc).mul_left (n.choose k))
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hk : k ∈ Finset.range ((k+c*p^(e+1)).succ) := by simp
  let F (i : ℕ) := n.choose i * (b*p^(e+1)).choose (k+c*p^(e+1)-i)
  change (∑ i ∈ Finset.range ((k+c*p^(e+1)).succ), F i) ≡ _ [MOD p^2]
  have hF : F k = n.choose k * (b*p^(e+1)).choose (c*p^(e+1)) := by simp [F]
  rw [← hF]
  apply Nat.sum_modEq_single (fun h => False.elim (h hk))
  intro i hi hik
  dsimp only [F]
  by_cases hin : n < i
  · rw [Nat.choose_eq_zero_of_lt hin, zero_mul]
  let j := k+c*p^(e+1)-i
  have hi' : i ≤ k+c*p^(e+1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hij : i+j = k+c*p^(e+1) := by dsimp [j]; omega
  have hj : ¬p^e ∣ j := by
    intro hd
    have hj0 := Nat.modEq_zero_iff_dvd.mpr hd
    have hc0 : c*p^(e+1) ≡ 0 [MOD p^e] := Nat.modEq_zero_iff_dvd.mpr
      ((pow_dvd_pow p (by omega : e ≤ e+1)).trans (dvd_mul_left _ _))
    have he : i ≡ k [MOD p^e] := by
      calc
        i ≡ i+j [MOD p^e] := by simpa using (hj0.add_left i).symm
        _ = k+c*p^(e+1) := hij
        _ ≡ k [MOD p^e] := by simpa using hc0.add_left k
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i < p^e),
      Nat.mod_eq_of_lt (by omega : k < p^e)] at he
    exact hik he
  exact Nat.modEq_zero_iff_dvd.mpr
    ((square_dvd_choose_of_not_dvd hp (by exact dvd_mul_left _ _) hj).trans (dvd_mul_left _ _))

private theorem choose_prime_step_mod_square {p : ℕ} (hp : p.Prime) :
    ((p+1)*p).choose p ≡ p+1 [MOD p^2] := by
  have h := choose_add_prime_power_modEq_one hp (p-1) 1 1 (by simpa using hp.pos)
  change ((p-1)+p^(1+1)).choose (p-1) ≡ 1 [MOD p^(1+1)] at h
  rw [Nat.choose_mul_right hp.ne_zero, show (p+1)*p-1 = (p-1)+p^(1+1) by
    rw [show 1+1=2 by decide,pow_two,Nat.add_mul,one_mul,add_comm (p*p) p,
      Nat.sub_add_comm hp.pos]]
  simpa only [mul_one] using h.mul_left (p+1)

private theorem one_add_pow_mod_square (p n : ℕ) :
    (p+1)^n ≡ 1+n*p [MOD p^2] := by
  induction n with
  | zero => simp only [pow_zero, zero_mul, add_zero, Nat.ModEq.refl]
  | succ n ih =>
    rw [pow_succ]
    have he : (1+n*p)*(p+1) = (1+(n+1)*p)+n*p^2 := by ring
    exact (ih.mul_right _).trans (he ▸ modEq_add_mul_right _ _ _)

private theorem exists_sparse_choose_in_zero_class {p M : ℕ} (hp : p.Prime)
    (hM : 0 < M) (hpM : p.Coprime M) (B : ℕ) :
    ∃ N > B, 2 ≤ N ∧ M ∣ N ∧ p ∣ N ∧
      ((p+1)*N-1).choose (N-1) ≡ 1 [MOD p^2] := by
  have ht : 0 < M.totient := Nat.totient_pos.mpr hM
  have hpow (s : ℕ) : p^(M.totient*s) ≡ 1 [MOD M] := by
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hpM).pow s
  have hfamily (l : ℕ) : ∃ N > B, 2 ≤ N ∧ p ∣ N ∧ N ≡ l+1 [MOD M] ∧
      ((p+1)*N-1).choose (N-1) ≡ (p+1)^l [MOD p^2] := by
    induction l with
    | zero =>
      let e := M.totient*(B+1)
      have he : B+1 ≤ e := Nat.le_mul_of_pos_left _ ht
      have hepos : 0 < e := by omega
      have hN : 2 ≤ p^e := hp.two_le.trans (by
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hepos)
      refine ⟨p^e, (by omega : B < e).trans (Nat.lt_pow_self hp.one_lt), hN,
        dvd_pow_self _ hepos.ne', hpow (B+1), ?_⟩
      rw [pow_zero, show (p+1)*p^e-1 = (p^e-1)+p^(e+1) by
        rw [Nat.add_mul, one_mul, pow_succ, mul_comm p]
        omega]
      exact choose_add_prime_power_modEq_one hp _ e 1 (by omega)
    | succ l ih =>
      obtain ⟨N,hNB,hN,hpN,hNM,hchoose⟩ := ih
      let s := (p+1)*N+2
      let e := M.totient*s
      have he : s ≤ e := Nat.le_mul_of_pos_left _ ht
      have hepos : 0 < e := by dsimp [s] at he; omega
      let e₀ := e-1
      have he₀ : e₀+1 = e := Nat.sub_add_cancel hepos
      have hsmall : (p+1)*N-1 < p^e₀ := by
        have hpowlt : e₀ < p^e₀ := Nat.lt_pow_self hp.one_lt
        dsimp only [s] at he
        dsimp only [e₀] at hpowlt ⊢
        omega
      let N' := N+p^e
      refine ⟨N', hNB.trans_le (Nat.le_add_right _ _), hN.trans (Nat.le_add_right _ _),
        Nat.dvd_add hpN (dvd_pow_self _ hepos.ne'), ?_, ?_⟩
      · simpa only [N',e,Nat.succ_eq_add_one,Nat.add_assoc] using hNM.add (hpow s)
      have h₀ := choose_sparse_block_mod_square hp
        (n := (p+1)*N-1) (k := N-1) (b := p+1) (c := 1) (e := e₀)
        (Nat.sub_le_sub_right (Nat.le_mul_of_pos_left N (by omega)) 1) hsmall (by omega)
      rw [he₀, one_mul, one_mul] at h₀
      have ht₁ : (p+1)*N'-1 = ((p+1)*N-1)+(p+1)*p^e := by
        dsimp [N']
        rw [Nat.mul_add]
        have h := Nat.le_mul_of_pos_left N (show 0 < p+1 by omega)
        omega
      have ht₂ : N'-1 = (N-1)+p^e := by dsimp [N']; omega
      rw [ht₁, ht₂, pow_succ]
      exact h₀.trans (hchoose.mul (choose_prime_step_mod_square hp))
  obtain ⟨t,htM⟩ := exists_linear_modEq 1 p 0 M hM hpM
  obtain ⟨N,hNB,hN,hpN,hNM,hchoose⟩ := hfamily (t*p)
  refine ⟨N,hNB,hN,Nat.modEq_zero_iff_dvd.mp (hNM.trans (by rwa [add_comm])),hpN,?_⟩
  exact hchoose.trans ((one_add_pow_mod_square p (t*p)).trans (by
    rw [mul_assoc, ← pow_two]
    exact modEq_add_mul_right _ _ _))

/-- When the interior count has two powers of the splitting prime and the
two arm coefficients have valuations one and zero, respectively, the transpose supplies
the parent and the original frame supplies every child. The parent residue
can be chosen coprime to its modulus, and the modulus can avoid prescribed prime factors. -/
theorem exists_unit_prime_refinement_using_transpose_avoiding {p : ℕ} (hp : p.Prime)
    (μ : YoungDiagram) (hμ : 0 < μ.colLen 0) (X U : ℕ)
    (hX : 0 < X) (hpX : p ∣ X) (hU : U.Coprime (p*X))
    (hW : subdiagramCount (dropFirstCol (dropFirstRow μ)) = p*X)
    (hu : subdiagramCount (dropFirstRow μ) = p*U)
    (hv : p.Coprime (subdiagramCount (dropFirstCol μ))) (M B : ℕ) (hM : 0 < M)
    (havoid : ∀ q : ℕ, q.Prime → q ∣ p*X → q ∣ M →
      ¬q ∣ subdiagramCount (dropFirstCol μ)) :
    ∃ m > B, m.Coprime M ∧ ∃ r t : ℕ, r.Coprime m ∧ RowProgressionSeed (extendCol μ.transpose t) m r ∧
      ∀ i : Fin p, ∃ b q : ℕ, q ∣ p*m ∧ ¬q ∣ m ∧
        RowProgressionSeed (extendCol μ b) q (r+m*i.val) := by
  let v := subdiagramCount (dropFirstCol μ)
  let C := subdiagramCount μ
  have hC : (p*U)*v < (p*X)*C := by
    have h := arm_shift_eq_interior_covariance μ hμ
    dsimp only at h
    rw [hW,hu] at h
    have hw := count_le_rowColumnCovarianceNumerator (dropFirstCol (dropFirstRow μ)).transpose
    rw [subdiagramCount_transpose,hW] at hw
    have hpos : 0 < ((p*X:ℕ):ℤ) := by exact_mod_cast Nat.mul_pos hp.pos hX
    have he : (0:ℤ) < ((p*X:ℕ):ℤ)*C-((p*U:ℕ):ℤ)*v := hpos.trans_le (h ▸ hw)
    exact_mod_cast (sub_pos.mp he)
  obtain ⟨t,hm,hr,hmM,hchildren⟩ :=
    exists_unit_transposed_arm_split_parameters hp hX hpX hU (count_pos _) hv hC M B hM havoid
  refine ⟨_,hm,hmM,_,t,hr,?_,?_⟩
  · simpa only [hW,hu] using rowProgressionSeed_extendCol_transpose μ hμ t
  · intro i
    obtain ⟨b,hq,hnew,hmatch⟩ := hchildren i
    refine ⟨b,_,hq,hnew,?_,?_⟩
    · rw [dropFirstRow_extendCol hμ,subdiagramCount_extendCol,hu,hW,mul_comm b]
    · rw [subdiagramCount_extendCol,mul_comm b]
      exact hmatch

/-- When the interior count has two powers of the splitting prime and the
two arm coefficients have valuations one and zero, respectively, the transpose supplies
the parent and the original frame supplies every child. The parent residue
can be chosen coprime to its modulus. -/
theorem exists_unit_prime_refinement_using_transpose {p : ℕ} (hp : p.Prime)
    (μ : YoungDiagram) (hμ : 0 < μ.colLen 0) (X U : ℕ)
    (hX : 0 < X) (hpX : p ∣ X) (hU : U.Coprime (p*X))
    (hW : subdiagramCount (dropFirstCol (dropFirstRow μ)) = p*X)
    (hu : subdiagramCount (dropFirstRow μ) = p*U)
    (hv : p.Coprime (subdiagramCount (dropFirstCol μ))) (B : ℕ) :
    ∃ m > B, ∃ r t : ℕ, r.Coprime m ∧ RowProgressionSeed (extendCol μ.transpose t) m r ∧
      ∀ i : Fin p, ∃ b q : ℕ, q ∣ p*m ∧ ¬q ∣ m ∧
        RowProgressionSeed (extendCol μ b) q (r+m*i.val) := by
  obtain ⟨m,hm,_,hr⟩ := exists_unit_prime_refinement_using_transpose_avoiding hp μ hμ X U
    hX hpX hU hW hu hv 1 B Nat.one_pos (fun q hq _ hq₁ => False.elim (hq.not_dvd_one hq₁))
  exact ⟨m,hm,hr⟩

private theorem exists_unit_prime_refinement_clipped_rectangle_avoiding {p N M : ℕ}
    (hp : p.Prime) (hN : 2 ≤ N) (hpN : p ∣ N) (hM : 0 < M) (hMN : M ∣ N)
    (hchoose : ((p+1)*N-1).choose (N-1) ≡ 1 [MOD p^2]) (B : ℕ) :
    let μ := clippedRectangle (N-1) (p*N)
    ∃ m > B, m.Coprime M ∧ ∃ r t : ℕ, r.Coprime m ∧ RowProgressionSeed (extendCol μ.transpose t) m r ∧
      ∀ i : Fin p, ∃ b q : ℕ, q ∣ p*m ∧ ¬q ∣ m ∧
        RowProgressionSeed (extendCol μ b) q (r+m*i.val) := by
  intro μ
  let w := N-1
  let h := p*N
  let W := subdiagramCount (dropFirstCol (dropFirstRow μ))
  let u := subdiagramCount (dropFirstRow μ)
  let v := subdiagramCount (dropFirstCol μ)
  have hw : 0 < w := by dsimp [w]; omega
  have hNw : w+1 = N := Nat.sub_add_cancel (by omega)
  have hh : 0 < h := Nat.mul_pos hp.pos (by omega)
  have hμ : 0 < μ.colLen 0 := clippedRectangle_pos _ _ hw
  have hhe : h = p*(w+1) := by rw [hNw]
  have hrow : dropFirstRow μ = clippedRectangle w (h-1) := by
    change dropFirstRow (clippedRectangle w h) = _
    conv_lhs => rw [← Nat.sub_add_cancel hh]
    exact dropFirstRow_clippedRectangle _ _
  have hcol : dropFirstCol μ = clippedRectangle (w-1) h := by
    change dropFirstCol (clippedRectangle w h) = _
    conv_lhs => rw [← Nat.sub_add_cancel hw]
    exact dropFirstCol_clippedRectangle _ _
  have hinner : dropFirstCol (clippedRectangle w (h-1)) = clippedRectangle (w-1) (h-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw]
    exact dropFirstCol_clippedRectangle _ _
  have hW : W+1 = (w+h).choose h := by
    dsimp only [W]
    rw [hrow,hinner,clippedRectangle_count_add_one,rectangle_count,
      Nat.sub_add_cancel hw,Nat.sub_add_cancel hh]
  have hu : u+1 = (w+1+h).choose h := by
    dsimp only [u]
    rw [hrow,clippedRectangle_count_add_one,rectangle_count,Nat.sub_add_cancel hh]
  have hv : v+1 = (w+(h+1)).choose (h+1) := by
    dsimp only [v]
    rw [hcol,clippedRectangle_count_add_one,rectangle_count,Nat.sub_add_cancel hw]
  have hWp : p^2 ∣ W := by
    have he : (w+h).choose h ≡ 1 [MOD p^2] := by
      rw [← Nat.choose_symm_add]
      have ht : w+h = (p+1)*N-1 := by dsimp [w,h]; rw [Nat.add_mul,one_mul]; omega
      rwa [ht]
    rw [← hW, add_comm W 1] at he
    have hh := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 W)).mp he.symm
    simpa only [Nat.add_sub_cancel_left] using hh
  obtain ⟨j,hj⟩ := hWp
  have hju : 0 < j := by
    have hWpos : 0 < W := count_pos _
    rw [hj] at hWpos
    exact Nat.pos_of_mul_pos_left hWpos
  have hue : u = (p+1)*W+p := by
    have h := rectangle_count_choose_succ_width w h
    rw [← hW,← hu,hhe] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ w)
    nlinarith only [h]
  have hvunit : p.Coprime v := hp.coprime_iff_not_dvd.mpr (fun he => by
    let : Fact p.Prime := ⟨hp⟩
    have hwdiv : p ∣ w+1 := hNw ▸ hpN
    have hhdiv : p ∣ h := by rw [hhe]; exact dvd_mul_right _ _
    have hn : (w+(h+1)) % p = 0 := by
      rw [show w+(h+1)=(w+1)+h by ring]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hwdiv hhdiv)
    have hh₁ : (h+1) % p = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hhdiv,zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := w+(h+1)) (k := h+1) (p := p)
    rw [hn,hh₁,show (0:ℕ).choose 1=0 by decide,zero_mul,← hv] at h
    have hd := Nat.modEq_zero_iff_dvd.mp h
    exact hp.not_dvd_one (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hd he))
  let U := (p+1)*p*j+1
  have hUj : U.Coprime j := by
    dsimp [U]
    rw [add_comm]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left _)
  have hUp : U.Coprime p := by
    rw [show U = 1+((p+1)*j)*p by dsimp [U]; ring]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left _)
  have hUc : U.Coprime (p*(p*j)) :=
    Nat.coprime_mul_iff_right.mpr ⟨hUp,Nat.coprime_mul_iff_right.mpr ⟨hUp,hUj⟩⟩
  have hWe : W = p*(p*j) := by rw [hj,pow_two,mul_assoc]
  have hue' : u = p*U := by rw [hue,hWe]; dsimp [U]; ring
  have havoid (q : ℕ) (hq : q.Prime) (hqW : q ∣ p*(p*j)) (hqM : q ∣ M) : ¬q ∣ v := by
    intro hqv
    have he := rectangle_count_choose_succ_height w h
    rw [← hv,← hW, Nat.mul_add, Nat.mul_add, mul_one, mul_one] at he
    have hqW' : q ∣ W := hWe ▸ hqW
    have hdiff : (h+1)*v-(w+h+1)*W = w := by omega
    have hqw : q ∣ w := hdiff ▸ Nat.dvd_sub
      (hqv.trans (dvd_mul_left _ _)) (hqW'.trans (dvd_mul_left _ _))
    have hq₁ := Nat.dvd_sub (hNw ▸ hqM.trans hMN) hqw
    rw [show w+1-w = 1 by omega] at hq₁
    exact hq.not_dvd_one hq₁
  exact exists_unit_prime_refinement_using_transpose_avoiding hp μ hμ (p*j) U
    (Nat.mul_pos hp.pos hju) (dvd_mul_right _ _) hUc hWe hue' hvunit M B hM havoid

/-- Clipped rectangles with growing side lengths give complete prime
refinements in residue classes coprime to their parent periods. -/
theorem exists_unit_prime_refinement_clipped_rectangle {p : ℕ} (hp : p.Prime)
    (k B : ℕ) (hk : 0 < k) :
    let μ := clippedRectangle (p^k-1) (p^(k+1))
    ∃ m > B, ∃ r t : ℕ, r.Coprime m ∧ RowProgressionSeed (extendCol μ.transpose t) m r ∧
      ∀ i : Fin p, ∃ b q : ℕ, q ∣ p*m ∧ ¬q ∣ m ∧
        RowProgressionSeed (extendCol μ b) q (r+m*i.val) := by
  intro μ
  have hN : 2 ≤ p^k := hp.two_le.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hk)
  have hpN : p ∣ p^k := dvd_pow_self _ hk.ne'
  have he : ((p+1)*p^k-1).choose (p^k-1) ≡ 1 [MOD p^2] := by
    rw [show (p+1)*p^k-1 = (p^k-1)+p^(k+1) by
      rw [Nat.add_mul, one_mul,pow_succ,mul_comm p]; omega]
    exact choose_add_prime_power_modEq_one hp _ k 1 (by omega)
  obtain ⟨m,hm,_,hr⟩ := exists_unit_prime_refinement_clipped_rectangle_avoiding hp hN hpN
    Nat.one_pos (one_dvd _) he B
  exact ⟨m,hm,by simpa only [pow_succ, mul_comm (p^k) p, μ] using hr⟩

/-- Every reduced residue class contains a reduced class with a complete
refinement of any prime arity coprime to the given modulus. The parent
shape still has a genuine period, which is coprime to the given modulus. -/
theorem exists_unit_prime_refinement_in_class {p M z : ℕ} (hp : p.Prime)
    (hM : 0 < M) (hpM : p.Coprime M) (hz : z.Coprime M) (B : ℕ) :
    ∃ m > B, m.Coprime M ∧ ∃ r : ℕ, r.Coprime (m*M) ∧ r ≡ z [MOD M] ∧
      ∃ μ : YoungDiagram, RowProgressionSeed μ m r ∧
        ∀ i : Fin p, ∃ ν : YoungDiagram, ∃ q : ℕ, q ∣ p*(m*M) ∧ ¬q ∣ m*M ∧
          RowProgressionSeed ν q (r+(m*M)*i.val) := by
  obtain ⟨N,_,hN,hMN,hpN,hchoose⟩ := exists_sparse_choose_in_zero_class hp hM hpM 0
  obtain ⟨m,hm,hmM,r,t,hr,hseed,hchildren⟩ :=
    exists_unit_prime_refinement_clipped_rectangle_avoiding hp hN hpN hM hMN hchoose B
  let S := m*M
  have hS : 0 < S := Nat.mul_pos (by omega) hM
  let R := Nat.chineseRemainder hmM r z
  let s := R.val+r*S
  have hR : s ≡ R.val [MOD S] := modEq_add_mul_right _ _ _
  have hsm : s ≡ r [MOD m] := (hR.of_mul_right _).trans R.property.1
  have hsM : s ≡ z [MOD M] := (hR.of_mul_left _).trans R.property.2
  have hs : s.Coprime S := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_modEq_right hsm hr,coprime_of_modEq_right hsM hz⟩
  refine ⟨m,hm,hmM,s,hs,hsM,_,⟨hseed.1,hseed.2.trans hsm.symm⟩,?_⟩
  intro i
  have hSi : s+S*i.val ≡ r [MOD m] := by
    rw [mul_comm S]
    exact ((modEq_add_mul_right _ _ _).of_mul_right M).trans hsm
  have hrs : r ≤ s+S*i.val := by
    have h := Nat.le_mul_of_pos_right r hS
    dsimp [s]
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hrs).mp hSi.symm
  have hei : s+S*i.val = r+m*k := by omega
  let j : Fin p := ⟨k%p,Nat.mod_lt _ hp.pos⟩
  have hij : s+S*i.val ≡ r+m*j.val [MOD p*m] := by
    rw [hei,mul_comm p m]
    exact (((Nat.mod_modEq k p).symm.mul_left' m).add_left r)
  obtain ⟨b,q,hq,hnew,hqseed⟩ := hchildren j
  have hnew' : ¬q ∣ S := by
    intro hdiv
    have hg := Nat.dvd_gcd hq hdiv
    change q ∣ (p*m).gcd (m*M) at hg
    rw [mul_comm m M,Nat.gcd_mul_right,hpM.gcd_eq_one,one_mul] at hg
    exact hnew hg
  refine ⟨_,q,hq.trans ?_,hnew',⟨hqseed.1,hqseed.2.trans (hij.of_dvd hq).symm⟩⟩
  rw [← mul_assoc]
  exact dvd_mul_right _ _


private theorem exists_unit_class_with_matching_tails {M z : ℕ} (hM : 0 < M)
    (hz : z.Coprime M) (k : ℕ) :
    ∃ S s : ℕ, 0 < S ∧ M ∣ S ∧ s ≡ z [MOD M] ∧ s.Coprime S ∧
      ∃ T : Finset YoungDiagram, T.card = k ∧ ∀ τ ∈ T,
        subdiagramCount τ ∣ S ∧ tailMatches τ s := by
  classical
  induction k with
  | zero => exact ⟨M,z,hM,dvd_rfl,.refl _,hz,∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨S,s,hS,hMS,hs,hsS,T,hT,hmatch⟩ := ih
    obtain ⟨p,hpS,hp⟩ := Nat.exists_infinite_primes (S+1)
    have hpS' : p.Coprime S :=
      hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hS h; omega)
    obtain ⟨m,hm,_,r,hr,hrs,μ,hseed,_⟩ := exists_unit_prime_refinement_in_class
      hp hS hpS' hsS S
    let τ := dropFirstRow μ
    have hτm : subdiagramCount τ = m := hseed.1
    have hτnot : τ ∉ T := by
      intro hmem
      have h := Nat.le_of_dvd hS ((hmatch τ hmem).1)
      omega
    have hS' : 0 < m*S := Nat.mul_pos (by omega) hS
    refine ⟨m*S,r,hS',hMS.trans (dvd_mul_left _ _),(hrs.of_dvd hMS).trans hs,hr,
      insert τ T,by rw [Finset.card_insert_of_notMem hτnot,hT],?_⟩
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hmem
    · refine ⟨hτm ▸ dvd_mul_right _ _,?_⟩
      exact (count_modEq_dropFirstRow_tailBase μ).symm.trans (hτm.symm ▸ hseed.2)
    · obtain ⟨hd,ht⟩ := hmatch σ hmem
      exact ⟨hd.trans (dvd_mul_left _ _),ht.trans (hrs.of_dvd hd).symm⟩

/-- Every reduced class contains a reduced subclass on which the number of
diagrams is eventually at least any prescribed bound. -/
theorem exists_unit_class_with_many_diagrams {M z : ℕ} (hM : 0 < M)
    (hz : z.Coprime M) (k : ℕ) :
    ∃ S s N : ℕ, 0 < S ∧ M ∣ S ∧ s ≡ z [MOD M] ∧ s.Coprime S ∧
      ∀ n ≥ N, n ≡ s [MOD S] →
        2*k ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} := by
  obtain ⟨S,s,hS,hMS,hs,hsc,T,hT,hmatch⟩ := exists_unit_class_with_matching_tails hM hz k
  refine ⟨S,s,T.sup tailBase,hS,hMS,hs,hsc,?_⟩
  intro n hn hmod
  have hset : {τ | τ ∈ T ∧ tailMatches τ n} = (T : Set YoungDiagram) := by
    ext τ
    exact ⟨And.left,fun h => ⟨h,(hmatch τ h).2.trans (hmod.of_dvd (hmatch τ h).1).symm⟩⟩
  have hle := twice_ncard_matching_tails_le T hn
  rwa [hset,Set.ncard_coe_finset,hT] at hle

/-- There are arbitrarily large primes in every reduced class with at least
any prescribed number of Young diagrams having that many subdiagrams. -/
theorem exists_large_prime_with_many_diagrams_in_class {M z : ℕ} (hM : 0 < M)
    (hz : z.Coprime M) (B k : ℕ) :
    ∃ n > B, n.Prime ∧ n ≡ z [MOD M] ∧
      2*k ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} := by
  obtain ⟨S,s,N,hS,hMS,hs,hsc,hcount⟩ := exists_unit_class_with_many_diagrams hM hz k
  obtain ⟨n,hn,hp,hnS⟩ := Nat.forall_exists_prime_gt_and_modEq (max N B) hS.ne' hsc
  exact ⟨n,(le_max_right _ _).trans_lt hn,hp,(hnS.of_dvd hMS).trans hs,
    hcount n ((le_max_left _ _).trans hn.le) hnS⟩

end CompleteRowRefinement

section RectangularPrimaryPeriods

private theorem rectangle_transpose_eq_rectangle (w h : ℕ) :
    (rectangle w h).transpose = rectangle h w := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [rectangle,YoungDiagram.mem_transpose,Prod.swap_prod_mk,mem_replicated_rows,and_comm]

private theorem rectangle_covariance_scaled (w h : ℕ) :
    ((w:ℤ)+1)*((h:ℤ)+1)*rowColumnCovarianceNumerator (rectangle w h) =
      ((w:ℤ)+(h:ℤ)+1)*(subdiagramCount (rectangle w h):ℤ)^2 := by
  let ν := rectangle (h+1) (w+1)
  let L := (h+w).choose w
  let U := (h+1+w).choose w
  let V := (h+(w+1)).choose (w+1)
  let C := (h+1+(w+1)).choose (w+1)
  have hν : 0 < ν.colLen 0 := by
    change 0 < (fromRows (List.replicate (w+1) (h+1))).colLen 0
    rw [colLen_replicated_rows _ _ (Nat.zero_lt_succ _)]
    exact Nat.zero_lt_succ _
  have hr : dropFirstRow ν = rectangle (h+1) w := dropFirstRow_replicate _ _
  have hc : dropFirstCol ν = rectangle h (w+1) := dropFirstCol_replicate _ _
  have hi : dropFirstCol (dropFirstRow ν) = rectangle h w :=
    hr.symm ▸ dropFirstCol_replicate _ _
  have he := arm_shift_eq_interior_covariance ν hν
  dsimp only at he
  rw [hi,hr,hc,rectangle_transpose_eq_rectangle,show ν = rectangle (h+1) (w+1) from rfl] at he
  simp only [rectangle_count] at he
  change (L:ℤ)*C - (U:ℤ)*V = _ at he
  have hL : subdiagramCount (rectangle w h) = L := by
    rw [← rectangle_transpose_eq_rectangle h w,subdiagramCount_transpose,rectangle_count]
  let z : ℤ := (w:ℤ)+(h:ℤ)+1
  have hU : ((h:ℤ)+1)*(U:ℤ)=z*L := by
    dsimp only [U,z,L]
    exact_mod_cast (by
      simpa only [add_comm h w] using rectangle_count_choose_succ_width h w :
      (h+1)*(h+1+w).choose w = (w+h+1)*(h+w).choose w)
  have hV : ((w:ℤ)+1)*(V:ℤ)=z*L := by
    dsimp only [V,z,L]
    exact_mod_cast (by
      simpa only [add_comm h w] using rectangle_count_choose_succ_height h w :
      (w+1)*(h+(w+1)).choose (w+1) = (w+h+1)*(h+w).choose w)
  have hC : ((h:ℤ)+1)*((w:ℤ)+1)*(C:ℤ)=z*(z+1)*L := by
    dsimp only [C,z,L]
    exact_mod_cast (by
      simpa only [add_comm h w,add_assoc] using rectangle_count_choose_succ_both h w :
      (h+1)*(w+1)*(h+1+(w+1)).choose (w+1) = (w+h+1)*(w+h+1+1)*(h+w).choose w)
  rw [hL]
  change ((w:ℤ)+1)*((h:ℤ)+1)*_ = z*_
  linear_combination -((w:ℤ)+1)*((h:ℤ)+1)*he +
    (L:ℤ)*hC - ((w:ℤ)+1)*(V:ℤ)*hU - z*(L:ℤ)*hV

open Filter in
/-- For every prime other than three, rectangles of width two yield a family
of local covariance values `p^k * (2*p^k+1) / 3` at that prime. -/
theorem tendsto_fiber_along_primary_width_two_covariance {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hk : 0 < k)
    (hg : Tendsto f l atTop)
    (hR : ∀ e, ∀ᶠ i in l, (3:ℤ)*(f i:ℤ) ≡ ((p^k:ℕ):ℤ)*(2*((p^k:ℕ):ℤ)+1)
      [ZMOD ((p^e:ℕ):ℤ)]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  let g := p^k
  let h := 2*g-2
  let d := h+1
  let σ := rectangle 2 h
  have hg₂ : 2 ≤ g := hp.two_le.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hk)
  have hh : h+2=2*g := by dsimp [h]; omega
  have hd : 0 < d := Nat.succ_pos _
  have hW : subdiagramCount σ = g*d := by
    have he := Nat.add_one_mul_choose_eq (h+1) 1
    simp only [Nat.choose_one_right] at he
    have hchoose : subdiagramCount σ = (h+2).choose 2 := by
      rw [show σ = rectangle 2 h from rfl,rectangle_count, (Nat.choose_symm_add (a:=2) (b:=h)).symm,add_comm 2 h]
    rw [← hchoose,hh] at he
    dsimp only [d]
    nlinarith only [he]
  have hS : firstRowSum σ = g*(2*h) := by
    have he := (rectangle_row_moments h 2).2
    change firstRowSum σ = _ at he
    rw [show 2+h=(h+1)+1 by omega,Nat.choose_succ_self_right,show h+1+1=h+2 by omega,hh] at he
    rw [he]
    ring
  have hAeq : 3*firstRowSum σ.transpose = 2*h*subdiagramCount σ := by
    have he := Nat.choose_succ_right_eq (h+2) 2
    rw [Nat.add_sub_cancel] at he
    have hA := (rectangle_row_moments 2 h).2
    change firstRowSum (rectangle h 2) = _ at hA
    rw [show σ.transpose=rectangle h 2 from rectangle_transpose_eq_rectangle 2 h,hA]
    have hchoose : subdiagramCount σ = (h+2).choose 2 := by
      rw [show σ = rectangle 2 h from rfl,rectangle_count,(Nat.choose_symm_add (a:=2) (b:=h)).symm,add_comm 2 h]
    rw [hchoose]
    nlinarith only [he]
  have hc3 : p.Coprime 3 := (hp.coprime_iff_not_dvd).mpr (fun he =>
    ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp he).elim hp.ne_one hp3)
  have hA : g ∣ firstRowSum σ.transpose := by
    apply (hc3.pow_left k).dvd_of_dvd_mul_left
    rw [hAeq,hW]
    exact (dvd_mul_right g d).trans (dvd_mul_left _ _)
  have hg1 : g*2 ≡ 1 [MOD d] := by
    rw [mul_comm g,← hh,show h+2=1+d by dsimp [d]; omega]
    simpa only [one_mul] using modEq_add_mul_right 1 1 d
  have hgc : g.Coprime d := Nat.coprime_of_mul_modEq_one 2 hg1
  have hcop : p.Coprime d := hgc.coprime_dvd_left (dvd_pow_self p hk.ne')
  let e₀ := d.totient*k-k
  have hphase : d ∣ p^e₀+2*h := by
    have hek : k+e₀ = d.totient*k := by
      have he := Nat.le_mul_of_pos_left k (Nat.totient_pos.mpr hd)
      dsimp only [e₀]
      omega
    have hm : g*p^e₀ ≡ 1 [MOD d] := by
      rw [show g=p^k from rfl,← pow_add,hek,pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient hcop).pow k
    have he := Nat.ModEq.cancel_left_of_coprime hgc.symm (hm.trans hg1.symm)
    exact Nat.modEq_zero_iff_dvd.mp ((he.add_right (2*h)).trans
      (Nat.modEq_zero_iff_dvd.mpr (⟨2,by dsimp [d]; ring⟩)))
  let z : ℤ := (d:ℤ)*((rowColumnMoment σ:ℤ)+1) - ((2*h:ℕ):ℤ)*firstRowSum σ.transpose
  have hz : 3*z = (d:ℤ)*(g:ℤ)*(2*(g:ℤ)+1) := by
    have hcov := rectangle_covariance_scaled 2 h
    norm_num only [Nat.cast_ofNat] at hcov
    rw [show (2:ℤ)+(h:ℤ)+1=(h:ℤ)+3 by ring] at hcov
    change (3:ℤ)*((h:ℤ)+1)*rowColumnCovarianceNumerator σ =
      ((h:ℤ)+3)*(subdiagramCount σ:ℤ)^2 at hcov
    have hh' : (h:ℤ)+2 = 2*(g:ℤ) := by exact_mod_cast hh
    have hd' : (d:ℤ) = (h:ℤ)+1 := rfl
    simp only [rowColumnCovarianceNumerator,hW,hS] at hcov
    push_cast at hcov
    rw [← hd'] at hcov
    have heq : (g:ℤ)*(d:ℤ)*(3*z-(d:ℤ)*(g:ℤ)*(2*(g:ℤ)+1)) = 0 := by
      dsimp only [z]
      push_cast
      linear_combination hcov + ((g:ℤ)^2*(d:ℤ)^2)*hh'
    have hpos : 0 < (g:ℤ)*(d:ℤ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < g) hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hpos.ne')
  apply tendsto_fiber_along_primary_power_covariance σ hp.one_lt hcop hW hS hA hphase hg
  intro e
  filter_upwards [hR e] with i hi
  change (d:ℤ)*(f i:ℤ) ≡ z [ZMOD ((p^e:ℕ):ℤ)]
  have he := hi.mul_left (d:ℤ)
  have he' : 3*((d:ℤ)*(f i:ℤ)) ≡ 3*z [ZMOD ((p^e:ℕ):ℤ)] := by
    rw [hz]
    change (d:ℤ)*(3*(f i:ℤ)) ≡ (d:ℤ)*((g:ℤ)*(2*(g:ℤ)+1)) [ZMOD ((p^e:ℕ):ℤ)] at he
    convert he using 1 <;> ring
  apply Int.modEq_iff_dvd.mpr
  have hh' := he'.dvd
  rw [← mul_sub,← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast] at hh'
  exact Int.natAbs_dvd_natAbs.mp ((hc3.pow_left e).dvd_of_dvd_mul_left hh')


/-- A fixed rectangle width of at least three cannot support arbitrarily
large heights with a feasible pure prime-power first-row period phase. -/
theorem height_le_factorial_of_primary_rectangle_phase {p k w h d s e : ℕ}
    (hp : p.Prime) (hw : 3 ≤ w) (hcop : p.Coprime d)
    (hL : subdiagramCount (rectangle w h) = p^k*d)
    (hS : firstRowSum (rectangle w h) = p^k*s)
    (hphase : d ∣ p^e+s) : h+2 ≤ w.factorial := by
  have hds : d.Coprime s := by
    by_contra hn
    obtain ⟨q,hq,hqd,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hqp : q ∣ p^e := by
      have he := Nat.dvd_sub (hqd.trans hphase) hqs
      simpa only [Nat.add_sub_cancel] using he
    exact hq.not_dvd_one ((hcop.pow_left e).gcd_eq_one ▸ Nat.dvd_gcd hqp hqd)
  have hmoment : (h+1)*firstRowSum (rectangle w h) =
      w*h*subdiagramCount (rectangle w h) := by
    have hsum := (rectangle_row_moments h w).2
    change firstRowSum (rectangle w h) = _ at hsum
    rw [hsum,rectangle_count]
    have he := Nat.choose_succ_right_eq (w+h) h
    rw [Nat.add_sub_cancel] at he
    linear_combination h*he
  rw [hL,hS] at hmoment
  have he : (h+1)*s=w*h*d := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
    simpa only [mul_left_comm (p^k),mul_assoc] using hmoment
  have hd : d ∣ h+1 := hds.dvd_of_dvd_mul_right (he ▸ dvd_mul_left d (w*h))
  have hf : (h+1).ascFactorial w = w.factorial*subdiagramCount (rectangle w h) := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose,rectangle_count]
    rw [add_comm h w, Nat.choose_symm_add (a:=w) (b:=h)]
  have ha : (h+1)*(h+2)*(h+3) ∣ (h+1).ascFactorial w := by
    have hs := Nat.ascFactorial_mul_ascFactorial (h+1) 3 (w-3)
    rw [show 3+(w-3)=w by omega] at hs
    have hc : (h+1).ascFactorial 3 = (h+1)*(h+2)*(h+3) := by
      simp [Nat.ascFactorial_succ,Nat.ascFactorial_zero]
      ring
    rw [hc] at hs
    exact ⟨(h+1+3).ascFactorial (w-3),hs.symm⟩
  have hh : (h+2)*(h+3) ∣ w.factorial*p^k := by
    have hb : (h+1).ascFactorial w ∣ w.factorial*p^k*(h+1) := by
      rw [hf,hL, mul_assoc]
      exact mul_dvd_mul_left w.factorial (mul_dvd_mul_left (p^k) hd)
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < h+1)
    simpa only [mul_assoc, mul_comm (w.factorial*p^k) (h+1)] using ha.trans hb
  by_cases hh₂ : p ∣ h+2
  · have hh₃ : ¬p ∣ h+3 := by
      intro hd'
      exact hp.not_dvd_one (by simpa only [show h+3-(h+2)=1 by omega] using Nat.dvd_sub hd' hh₂)
    have hcop' := ((hp.coprime_iff_not_dvd.mpr hh₃).symm).pow_right k
    have he' : h+3 ∣ w.factorial :=
      hcop'.dvd_of_dvd_mul_right ((dvd_mul_left _ _).trans hh)
    exact (by omega : h+2 ≤ h+3).trans (Nat.le_of_dvd w.factorial_pos he')
  · have hcop' := ((hp.coprime_iff_not_dvd.mpr hh₂).symm).pow_right k
    have he' : h+2 ∣ w.factorial :=
      hcop'.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hh)
    exact Nat.le_of_dvd w.factorial_pos he'


/-- For width at least three, an actual prime-power period at or above
the primary exponent of the lower rectangle already bounds its height. -/
theorem height_le_factorial_of_rectangular_power_period {p k w h d e a : ℕ}
    (hp : p.Prime) (hw : 3 ≤ w) (hcop : p.Coprime d)
    (hL : subdiagramCount (rectangle w h) = p^k*d)
    (ha : (rectangle w h).rowLen 0 ≤ a) (he : k ≤ e)
    (hperiod : subdiagramCount (prependRow a (rectangle w h) ha) = p^e) :
    h+2 ≤ w.factorial := by
  have hsum := subdiagramCount_prependRow_add_firstRowSum (rectangle w h) ha
  rw [hperiod,hL,← Nat.sub_add_cancel he, pow_add] at hsum
  have hg : p^k ∣ firstRowSum (rectangle w h) := by
    have hdvd : p^k ∣ (a+1)*(p^k*d) := (dvd_mul_right (p^k) d).trans (dvd_mul_left _ _)
    have hh := Nat.dvd_sub (hsum.symm ▸ hdvd) (dvd_mul_left (p^k) (p^(e-k)))
    simpa only [Nat.add_sub_cancel_left] using hh
  obtain ⟨s,hs⟩ := hg
  rw [hs,mul_comm (p^(e-k)),← mul_add,mul_left_comm (a+1)] at hsum
  have hphase := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) hsum
  exact height_le_factorial_of_primary_rectangle_phase hp hw hcop hL hs
    ⟨a+1,hphase.trans (mul_comm _ _)⟩

end RectangularPrimaryPeriods

section RectangularShiftedPowers

/-- A large power dividing a shifted, scaled count can be distributed between
the two arms of a width-two rectangle, giving a pointwise lower bound. -/
theorem rectangle_width_two_fiber_ge_of_power {g p j F M n : ℕ}
    (hg : 2 ≤ g) (hp : 1 < p) (hP : p ≡ 1 [MOD 3*(2*g-1)])
    (hF : 0 < F) (hFmod : F ≡ 2 [MOD 2*g-1])
    (hM : 2*g+1 ≤ M) (hMmod : M ≡ 2*g+1 [MOD 3])
    (hn : 3*n = g*(2*g+1+F*M*p^j)) :
    j ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n ∧
      dropFirstCol (dropFirstRow ν) = rectangle 2 (2*g-2)} := by
  let h := 2*g-2
  let d := h+1
  let s := 2+h+1
  have hh : h+2=2*g := by dsimp only [h]; omega
  have hd : d=2*g-1 := by dsimp only [d]; omega
  have hs : s=2*g+1 := by dsimp only [s]; omega
  have hs' : s=2+d := by dsimp only [s,d]; omega
  have hP₃ : p ≡ 1 [MOD 3] := hP.of_dvd (dvd_mul_right _ _)
  have hPd : p ≡ 1 [MOD d] := hP.of_dvd (by rw [hd]; exact dvd_mul_left _ _)
  have hp₀ : 0 < p := by omega
  have hpD : 3*d ≤ p-1 := by
    rw [hd]
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hp.le).mp hP.symm)
  let X (t : Fin j) := M*p^(j-(t.val+1))
  let Y (t : Fin j) := F*p^(t.val+1)
  have hab (t : Fin j) : ∃ a b : ℕ, Y t = s+d*a ∧ X t = s+3*b := by
    have hX : X t ≡ s [MOD 3] := by
      have hm := (hP₃.pow (j-(t.val+1))).mul_left M
      exact (by simpa only [X,one_pow,mul_one] using hm : X t ≡ M [MOD 3]).trans (hs.symm ▸ hMmod)
    have hY : Y t ≡ s [MOD d] := by
      have hm := (hPd.pow (t.val+1)).mul_left F
      have hv : s ≡ 2 [MOD d] := by
        rw [hs']
        simpa only [one_mul] using modEq_add_mul_right 2 1 d
      have hFmod' : F ≡ 2 [MOD d] := hd.symm ▸ hFmod
      exact ((by simpa only [Y,one_pow,mul_one] using hm : Y t ≡ F [MOD d]).trans hFmod').trans hv.symm
    have hleX : s ≤ X t := (hs.symm ▸ hM).trans (Nat.le_mul_of_pos_right _ (pow_pos hp₀ _))
    have hleY : s ≤ Y t := by
      have he : p ≤ p^(t.val+1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right hp₀ (by omega : 1 ≤ t.val+1)
      have hsP : s ≤ p := by dsimp only [d] at hpD; dsimp only [s]; omega
      exact hsP.trans (he.trans (Nat.le_mul_of_pos_left _ hF))
    obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hleY).mp hY.symm
    obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hleX).mp hX.symm
    exact ⟨a,b,by omega,by omega⟩
  choose a b he using hab
  let μ := rectangle 3 (h+1)
  have hμ : 0 < μ.colLen 0 := by
    change 0 < (fromRows (List.replicate (h+1) 3)).colLen 0
    rw [colLen_replicated_rows _ _ (by decide)]
    exact Nat.succ_pos _
  have hδ : dropFirstCol (dropFirstRow μ) = rectangle 2 h := by
    change dropFirstCol (dropFirstRow (fromRows (List.replicate (h+1) (2+1)))) = _
    rw [dropFirstRow_replicate,dropFirstCol_replicate]
    rfl
  have hW : (2+h).choose h = g*d := by
    rw [← Nat.choose_symm_add (a:=2) (b:=h),add_comm 2 h,hh,mul_comm 2 g,
      Nat.choose_mul_right (by decide : 2 ≠ 0),Nat.choose_one_right]
    congr 1
    omega
  let N (t : Fin j) := extendRow (extendCol μ (b t)) (a t)
  have hcount (t : Fin j) : subdiagramCount (N t) = n := by
    have hprod : X t*Y t=F*M*p^j := by
      calc
        _ = (F*M)*(p^(j-(t.val+1))*p^(t.val+1)) := by dsimp only [X,Y]; ring
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel (Nat.succ_le_of_lt t.isLt)]
    have hc := rectangular_arm_count 2 h (a t) (b t)
    change 3*d*subdiagramCount (N t) = (2+h).choose h *
      ((s+3*b t)*(s+d*a t)+s) at hc
    rw [hW,← (he t).1,← (he t).2,hprod] at hc
    have hC : d*(3*subdiagramCount (N t)) = d*(3*n) := by
      calc
        _ = 3*d*subdiagramCount (N t) := by ring
        _ = g*d*(F*M*p^j+s) := hc
        _ = d*(3*n) := by rw [hn,← hs]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      (Nat.eq_of_mul_eq_mul_left (by dsimp only [d]; omega) hC)
  let T : Set YoungDiagram := {ν | subdiagramCount ν = n ∧
    dropFirstCol (dropFirstRow ν) = rectangle 2 h}
  let : Finite T := ((subdiagramCount_fiber_finite n).subset (fun _ hz => hz.1)).to_subtype
  let f (t : Fin j) : T := ⟨N t,hcount t,(dropFirstCol_dropFirstRow_extend_arms μ hμ _ _).trans hδ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have ho := congrArg (fun ν : T => ν.val.rowLen 0) hxy
    change (N x).rowLen 0 = (N y).rowLen 0 at ho
    dsimp only [N] at ho
    rw [rowLen_extend_arms μ hμ _ _,rowLen_extend_arms μ hμ _ _] at ho
    have heq : a x = a y := Nat.add_left_cancel ho
    have hy : Y x = Y y := by rw [(he x).1,(he y).1,heq]
    dsimp only [Y] at hy
    exact Fin.ext (Nat.add_right_cancel (Nat.pow_right_injective hp
      (Nat.eq_of_mul_eq_mul_left hF hy)))
  have hle := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_fin,Nat.card_coe_set_eq] at hle

/-- A single explicit count for each pair of parameters has at least `j`
different diagrams, all with the same prescribed width-two interior. -/
theorem rectangle_width_two_fiber_ge_on_explicit_counts (g j : ℕ) (hg : 2 ≤ g) :
    let p := 1+3*(2*g-1)
    let n := (g*(2*g+1)*(1+2*p^j))/3
    j ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n ∧
      dropFirstCol (dropFirstRow ν) = rectangle 2 (2*g-2)} := by
  intro p n
  have hp : 1 < p := by dsimp only [p]; omega
  have hP : p ≡ 1 [MOD 3*(2*g-1)] := by
    simpa only [p,one_mul] using modEq_add_mul_right 1 1 (3*(2*g-1))
  have h₃ : p^j ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (hP.of_dvd (dvd_mul_right _ _)).pow j
  have hdiv : 3 ∣ 1+2*p^j :=
    Nat.modEq_zero_iff_dvd.mp (((h₃.mul_left 2).add_left 1).trans (by decide))
  have hn : 3*n = g*(2*g+1+2*(2*g+1)*p^j) := by
    dsimp only [n]
    rw [Nat.mul_div_cancel' (hdiv.trans (dvd_mul_left _ _))]
    ring
  exact rectangle_width_two_fiber_ge_of_power hg hp hP (by decide) (Nat.ModEq.refl _)
    le_rfl (Nat.ModEq.refl _) hn


/-- Arbitrarily large primes congruent to two modulo three have arbitrarily
many exact witnesses with interior the two-by-four rectangle. -/
theorem exists_prime_with_many_width_two_diagrams (j B : ℕ) :
    ∃ n > B, n.Prime ∧ n ≡ 2 [MOD 3] ∧
      j ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n ∧
        dropFirstCol (dropFirstRow ν) = rectangle 2 4} := by
  let Q := 22*16^j
  let a := 7+7*Q
  have hQ : 0 < Q := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hQ₃ : Q ≡ 1 [MOD 3] := by
    have hq : Q ≡ 22 [MOD 3] := by
      simpa only [Q,one_pow,mul_one] using ((by decide : (16:ℕ) ≡ 1 [MOD 3]).pow j).mul_left 22
    exact hq.trans (by decide)
  have ha₃ : a ≡ 2 [MOD 3] := ((hQ₃.mul_left 7).add_left 7).trans (by decide)
  have haQ : a ≡ 7 [MOD Q] := by
    exact modEq_add_mul_right 7 7 Q
  have h7Q : (7:ℕ).Coprime Q :=
    Nat.coprime_mul_iff_right.mpr ⟨by decide,(by decide : Nat.Coprime 7 16).pow_right _⟩
  have hcop : a.Coprime (3*Q) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_modEq_right ha₃ (by decide),coprime_of_modEq_right haQ h7Q⟩
  obtain ⟨n,hn,hprime,hnmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max B a)
    (Nat.mul_pos (by decide) hQ).ne' hcop
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (le_max_right _ _ |>.trans hn.le)).mp hnmod.symm
  let M := 7+t*3
  have hM : 7 ≤ M := Nat.le_add_right _ _
  have hMmod : M ≡ 7 [MOD 3] := modEq_add_mul_right 7 t 3
  have he : 3*n = 3*(2*3+1+22*M*16^j) := by
    have hn' : n = a+(3*Q)*t := by omega
    rw [hn']
    dsimp only [a,Q,M]
    ring
  refine ⟨n,(le_max_left _ _).trans_lt hn,hprime,(hnmod.of_mul_right Q).trans ha₃,?_⟩
  exact rectangle_width_two_fiber_ge_of_power (g := 3) (p := 16) (F := 22)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa only using hM) hMmod he

end RectangularShiftedPowers

section BinaryRectangleSplits

private theorem six_mul_choose_three (w : ℕ) :
    6*(w+3).choose 3 = (w+1)*(w+2)*(w+3) := by
  have h₁ := Nat.choose_succ_right_eq (w+3) 1
  have h₂ := Nat.choose_succ_right_eq (w+3) 2
  rw [Nat.choose_one_right, show w+3-1=w+2 by omega] at h₁
  rw [show w+3-2=w+1 by omega] at h₂
  calc
    _ = 2*((w+3).choose 3 * 3) := by ring
    _ = ((w+3).choose 2 * 2)*(w+1) := by rw [h₂]; ring
    _ = _ := by rw [h₁]; ring

/-- Two rectangular interiors of unbounded sizes seed both lifts of a class.
The three-row rectangle and the row have a common offset but their slopes
for the first-column extension yield different lifts. -/
theorem exists_rectangular_binary_split (j B : ℕ) :
    let w := 24*j+10
    let r := (2*j+1)*(12*j+7)*(24*j+13)
    ∃ m > B, r < m ∧ ∃ b₀ b₁ : ℕ,
      RowProgressionSeed (extendCol (rectangle (2*r-1) 2) b₀) (2*m) r ∧
      RowProgressionSeed (extendCol (rectangle (w+1) 4) b₁) (2*m) (r+m) := by
  intro w r
  let D := (2*j+1)*(w+3)
  let P := (w+1)*D
  let s := 2*r-1
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hs : s+1=2*r := by dsimp [s]; omega
  have hspos : 0 < s := by omega
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hPpos : 0 < P := Nat.mul_pos (Nat.zero_lt_succ _) hDpos
  have hSix : 24*r = (w+2)*(w+3)*(w+4) := by dsimp [w,r]; ring
  have hc₁ : (w+1).Coprime s := by
    let g := (w+1).gcd s
    let x := w+1
    have hx : x*(x*x+6*x+11) = 12*s+6 := by
      have he : (w+2)*(w+3)*(w+4) = x*(x*x+6*x+11)+6 := by dsimp [x]; ring
      nlinarith only [hSix,he,hs]
    have hgw : g ∣ w+1 := Nat.gcd_dvd_left _ _
    have hgs : g ∣ s := Nat.gcd_dvd_right _ _
    have he : g ∣ 12*s+6 := hx ▸ dvd_mul_of_dvd_left hgw _
    have hg6 : g ∣ 6 := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub he (dvd_mul_of_dvd_right hgs 12)
    have hw6 : (w+1).Coprime 6 := by
      rw [show w+1=11+(4*j)*6 by dsimp [w]; ring, Nat.coprime_add_mul_right_left]
      decide
    have hgd : g ∣ (w+1).gcd 6 := Nat.dvd_gcd hgw hg6
    rw [hw6.gcd_eq_one] at hgd
    exact Nat.dvd_one.mp hgd
  have hc₂ : s.Coprime D := by
    have he : D ∣ 2*r := by
      refine ⟨2*(12*j+7),?_⟩
      dsimp [D,r,w]
      ring
    have h : s.Coprime (2*r) := by rw [← hs,Nat.coprime_self_add_right]; simp
    exact h.coprime_dvd_right he
  have hcop : P.Coprime s := Nat.coprime_mul_iff_left.mpr ⟨hc₁,hc₂.symm⟩
  let x := Nat.chineseRemainder hcop (2*r) r
  let m := x.val+(max B (2*r)+1)*(P*s)
  have hlarge : max B (2*r)+1 ≤ m := by
    exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos hPpos hspos)).trans (Nat.le_add_left _ _)
  have hmB : B < m := ((le_max_left _ _).trans_lt (Nat.lt_succ_self _)).trans_le hlarge
  have hm₂r : 2*r ≤ m := (le_max_right _ _).trans ((Nat.le_succ _).trans hlarge)
  have hmR : r < m := by omega
  have hmP : m ≡ 2*r [MOD P] := by
    have he : m ≡ x.val [MOD P] := by
      dsimp only [m]
      rw [mul_left_comm (max B (2*r)+1) P s, mul_comm P]
      exact modEq_add_mul_right _ _ _
    exact he.trans x.property.1
  have hmS : m ≡ r [MOD s] := by
    have he : m ≡ x.val [MOD s] := by
      apply Nat.ModEq.symm
      refine (Nat.modEq_iff_dvd' (Nat.le_add_right x.val _)).mpr ?_
      rw [Nat.add_sub_cancel_left]
      exact dvd_mul_of_dvd_right (dvd_mul_left s P) _
    exact he.trans x.property.2
  obtain ⟨t₀,ht₀⟩ := (Nat.modEq_iff_dvd' hmR.le).mp hmS.symm
  obtain ⟨b₁,hb₁⟩ := (Nat.modEq_iff_dvd' hm₂r).mp hmP.symm
  have hq₀ : 2*r+s*(2*t₀) = 2*m := by
    have hm' : m=r+s*t₀ := by omega
    rw [hm']
    ring
  have hq₁ : 4*r+b₁*(2*P) = 2*m := by
    have hm' : m=2*r+P*b₁ := by omega
    rw [hm']
    ring
  have hU : (w+1+3).choose 3 = 4*r := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    rw [six_mul_choose_three (w+1), ← hSix]
    ring
  have hW : (w+3).choose 3 = 2*P := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    rw [six_mul_choose_three w]
    dsimp [P,D,w]
    ring
  let e := s-1
  have he : e+1=s := by omega
  have hseed₀ : RowProgressionSeed (extendCol (rectangle s 2) (2*t₀)) (2*m) r := by
    have hperiod := rectangle_column_period e 1 (2*t₀)
    simp only [he,Nat.choose_one_right,hs] at hperiod
    rw [mul_comm (2*t₀) s,hq₀] at hperiod
    refine ⟨hperiod,?_⟩
    have hbase := rectangle_column_base_scaled e 1 (2*t₀)
    rw [he, hperiod] at hbase
    simp only [Nat.choose_one_right,hs] at hbase
    change subdiagramCount (extendCol (rectangle s 2) (2*t₀)) ≡ r [MOD 2*m]
    rw [show subdiagramCount (extendCol (rectangle s 2) (2*t₀)) = r+r*(2*m) by nlinarith only [hbase]]
    exact modEq_add_mul_right _ _ _
  have hseed₁ : RowProgressionSeed (extendCol (rectangle (w+1) 4) b₁) (2*m) (r+m) := by
    have hperiod := rectangle_column_period w 3 b₁
    rw [hU,hW,hq₁] at hperiod
    refine ⟨hperiod,?_⟩
    have hbase := rectangle_column_base_scaled w 3 b₁
    rw [hU,hperiod] at hbase
    have he : w+3+1 = 2*(12*j+7) := by dsimp [w]; ring
    rw [he] at hbase
    change subdiagramCount (extendCol (rectangle (w+1) 4) b₁) ≡ r+m [MOD 2*m]
    rw [show subdiagramCount (extendCol (rectangle (w+1) 4) b₁) = (r+m)+(6*j+3)*(2*m) by
      nlinarith only [hbase]]
    exact modEq_add_mul_right _ _ _
  exact ⟨m,hmB,hmR,2*t₀,b₁,hseed₀,hseed₁⟩

end BinaryRectangleSplits

section TernaryExactSplit

private theorem dropFirstCol_fromRows_map (rows : List ℕ) :
    dropFirstCol (fromRows rows) = fromRows (rows.map (·-1)) := by
  induction rows with
  | nil =>
    apply SetLike.ext
    rintro ⟨i,j⟩
    simp [fromRows, mem_dropFirstCol]
  | cons w rows ih =>
    apply SetLike.ext
    rintro ⟨i,j⟩
    cases i with
    | zero =>
      simp only [mem_dropFirstCol, List.map_cons, fromRows, mem_prependRow_zero]
      omega
    | succ i =>
      simp only [mem_dropFirstCol, List.map_cons, fromRows, mem_prependRow_succ, mem_capWidth]
      rw [← ih, mem_dropFirstCol]
      exact and_congr_right (fun _ => by omega)

private theorem fromRows_column_coefficients (w : ℕ) (rows : List ℕ)
    (hw : 0 < w) (hf : rows.headD 0 ≤ w) (b : ℕ) :
    let μ := fromRows (w::rows)
    subdiagramCount (dropFirstRow (extendCol μ b)) =
      fastCount (rows.headD 0) rows + b*fastCount ((rows.map (·-1)).headD 0) (rows.map (·-1)) ∧
    subdiagramCount (extendCol μ b) =
      fastCount w (w::rows) + b*fastCount (w-1) ((w-1)::rows.map (·-1)) := by
  intro μ
  have hμ : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa only [μ,rowLen_fromRows_cons] using hw))
  have hr : dropFirstRow μ = fromRows rows := dropFirstRow_fromRows_cons hf
  constructor
  · rw [dropFirstRow_extendCol hμ,hr,subdiagramCount_extendCol,dropFirstCol_fromRows_map]
    simp only [subdiagramCount_fromRows, fastCount_eq]
  · rw [subdiagramCount_extendCol]
    change subdiagramCount (fromRows (w::rows)) + b*subdiagramCount (dropFirstCol (fromRows (w::rows))) = _
    rw [dropFirstCol_fromRows_map,List.map_cons]
    simp only [subdiagramCount_fromRows,List.headD_cons,fastCount_eq]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- A full ternary refinement with witnesses for the parent and all three child
residues. Its parent periods form an unbounded arithmetic progression. -/
theorem exact_ternary_refinement_shift_286 (k : ℕ) :
    let m := 134487676823 + 229679690940*k
    RowProgressionSeed (extendCol (rectangle 571 2) (235530081+402241140*k)) m 286 ∧
    RowProgressionSeed (extendCol (fromRows ([8,8,6,3,3,3]++List.replicate 20 2))
      (224645328+383652045*k)) (3*m) 286 ∧
    RowProgressionSeed (extendCol (fromRows [20,20,8,4,4,3])
      (237191668+405078820*k)) (3*m) (286+m) ∧
    RowProgressionSeed (extendCol (fromRows [23,23,12,10])
      (340475130+581467572*k)) (3*m) (286+2*m) := by
  intro m
  let bP := 235530081+402241140*k
  let b₀ := 224645328+383652045*k
  let b₁ := 237191668+405078820*k
  let b₂ := 340475130+581467572*k
  let a₀ := [8,6,3,3,3] ++ List.replicate 20 2
  let a₁ := [20,8,4,4,3]
  let a₂ := [23,12,10]
  have hP := rectangle_column_period 570 1 bP
  have cP := rectangle_column_base 570 1 bP
  norm_num [Nat.choose_one_right,Nat.choose_two_right] at hP cP
  have eP : subdiagramCount (dropFirstRow (extendCol (rectangle 571 2) bP)) = 572+bP*571 ∧
      subdiagramCount (extendCol (rectangle 571 2) bP) = 163878+bP*163306 := ⟨hP,cP⟩
  have h₀ := fromRows_column_coefficients 8 a₀ (by decide) (by decide) b₀
  have h₁ := fromRows_column_coefficients 20 a₁ (by decide) (by decide) b₁
  have h₂ := fromRows_column_coefficients 23 a₂ (by decide) (by decide) b₂
  have d₀ : fastCount (a₀.headD 0) a₀ = 21381 ∧
      fastCount ((a₀.map (·-1)).headD 0) (a₀.map (·-1)) = 1796 ∧
      fastCount 8 (8::a₀) = 64429 ∧ fastCount 7 (7::a₀.map (·-1)) = 5388 := by decide +kernel
  have d₁ : fastCount (a₁.headD 0) a₁ = 3201 ∧
      fastCount ((a₁.map (·-1)).headD 0) (a₁.map (·-1)) = 1701 ∧
      fastCount 20 (20::a₁) = 26961 ∧ fastCount 19 (19::a₁.map (·-1)) = 14175 := by decide +kernel
  have d₂ : fastCount (a₂.headD 0) a₂ = 1419 ∧
      fastCount ((a₂.map (·-1)).headD 0) (a₂.map (·-1)) = 1185 ∧
      fastCount 23 (23::a₂) = 12584 ∧ fastCount 22 (22::a₂.map (·-1)) = 10270 := by decide +kernel
  have e₀ : subdiagramCount (dropFirstRow (extendCol (fromRows (8::a₀)) b₀)) = 21381+b₀*1796 ∧
      subdiagramCount (extendCol (fromRows (8::a₀)) b₀) = 64429+b₀*5388 := by
    rcases d₀ with ⟨hU,hW,hC,hV⟩
    exact ⟨by simpa only [hU,hW] using h₀.1, by simpa only [hC,hV] using h₀.2⟩
  have e₁ : subdiagramCount (dropFirstRow (extendCol (fromRows (20::a₁)) b₁)) = 3201+b₁*1701 ∧
      subdiagramCount (extendCol (fromRows (20::a₁)) b₁) = 26961+b₁*14175 := by
    rcases d₁ with ⟨hU,hW,hC,hV⟩
    exact ⟨by simpa only [hU,hW] using h₁.1, by simpa only [hC,hV] using h₁.2⟩
  have e₂ : subdiagramCount (dropFirstRow (extendCol (fromRows (23::a₂)) b₂)) = 1419+b₂*1185 ∧
      subdiagramCount (extendCol (fromRows (23::a₂)) b₂) = 12584+b₂*10270 := by
    rcases d₂ with ⟨hU,hW,hC,hV⟩
    exact ⟨by simpa only [hU,hW] using h₂.1, by simpa only [hC,hV] using h₂.2⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact eP.1.trans (by dsimp [bP,m]; omega)
  · change subdiagramCount (extendCol (rectangle 571 2) bP) ≡ 286 [MOD m]
    rw [eP.2, show 163878+bP*163306 = 286+286*m by dsimp [bP,m]; omega]
    exact modEq_add_mul_right _ _ _
  · exact e₀.1.trans (by dsimp [b₀,m]; omega)
  · change subdiagramCount (extendCol (fromRows (8::a₀)) b₀) ≡ 286 [MOD 3*m]
    rw [e₀.2, show 64429+b₀*5388 = 286+3*(3*m) by dsimp [b₀,m]; omega]
    exact modEq_add_mul_right _ _ _
  · exact e₁.1.trans (by dsimp [b₁,m]; omega)
  · change subdiagramCount (extendCol (fromRows (20::a₁)) b₁) ≡ 286+m [MOD 3*m]
    rw [e₁.2, show 26961+b₁*14175 = (286+m)+8*(3*m) by dsimp [b₁,m]; omega]
    exact modEq_add_mul_right _ _ _
  · exact e₂.1.trans (by dsimp [b₂,m]; omega)
  · change subdiagramCount (extendCol (fromRows (23::a₂)) b₂) ≡ 286+2*m [MOD 3*m]
    rw [e₂.2, show 12584+b₂*10270 = (286+2*m)+8*(3*m) by dsimp [b₂,m]; omega]
    exact modEq_add_mul_right _ _ _

end TernaryExactSplit

section BalancedArmExamples

private theorem colLen_fromRows_of_positive (rows : List ℕ)
    (h : ∀ v ∈ rows, 0 < v) : (fromRows rows).colLen 0 = rows.length := by
  induction rows with
  | nil =>
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hm : (0,0) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_colLen.mpr hpos
    simp at hm
  | cons w rows ih =>
    have hw := h w List.mem_cons_self
    have hc : (capWidth w (fromRows rows)).colLen 0 = (fromRows rows).colLen 0 := by
      apply eq_of_lt_iff_lt
      intro i
      simp only [← YoungDiagram.mem_iff_lt_colLen, mem_capWidth, and_iff_left hw]
    rw [fromRows, mixedMoment_colLen_prependRow _ _ hw, hc,
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv)), List.length_cons]

private theorem armFrame_fromRows_of_positive (rows : List ℕ) (h : ∀ v ∈ rows, 0 < v) :
    armFrame (fromRows rows) = fromRows ((rows.headD 0+1)::rows.map (·+1)) := by
  have hrow : (rows.map (·+1)).headD 0 ≤ rows.headD 0+1 := by cases rows <;> simp
  apply eq_of_interior_and_arm_lengths
  · rw [rowLen_armFrame, rowLen_fromRows, rowLen_fromRows_cons]
  · rw [colLen_armFrame, colLen_fromRows_of_positive rows h, colLen_fromRows_of_positive]
    · simp
    · intro v hv
      rcases List.mem_cons.mp hv with he | hm
      · omega
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
        omega
  · rw [armFrame_interior, dropFirstRow_fromRows_cons hrow, dropFirstCol_fromRows_map]
    simp [Function.comp_def]

set_option maxRecDepth 10000 in
/-- This fixed interior exhibits unbounded multiplicity when the quotient in the
class 30 modulo 110 is divisible by a growing power of any integer greater than one. -/
theorem subdiagramCount_fiber_ge_of_power_dvd_shift_thirty {M q k : ℕ}
    (hM : 0 < M) (hq : 1 < q) (hd : q^(k+3) ∣ M) :
    k+1 ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = 30+110*M} := by
  let δ := fromRows [4,3,3,1,1,1,1,1]
  have hframe : armFrame δ = fromRows [5,5,4,4,2,2,2,2,2] :=
    armFrame_fromRows_of_positive [4,3,3,1,1,1,1,1] (by decide)
  have hw : subdiagramCount δ = 110 := by
    dsimp only [δ]
    rw [subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hu : subdiagramCount (dropFirstRow (armFrame δ)) = subdiagramCount δ * 4 := by
    rw [hframe, dropFirstRow_fromRows_cons (by decide), hw, subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hv : subdiagramCount (dropFirstCol (armFrame δ)) = subdiagramCount δ * 2 := by
    rw [hframe, dropFirstCol_fromRows_map, hw, subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hc : subdiagramCount (armFrame δ) = 30 + subdiagramCount δ * 4 * 2 := by
    rw [hframe, hw, subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hA : 4 ≤ q^2 := by nlinarith
  have hB : 2 ≤ q^1 := by rw [pow_one]; omega
  have he : q^(2+k+1) ∣ M := by simpa only [show 2+k+1 = k+3 by omega] using hd
  have h := interior_fiber_ge_of_balanced_power_dvd δ 4 2 30 M q 2 1 k hu hv hc hq hM hA hB he
  rw [hw] at h
  exact h.trans (Set.ncard_le_ncard (fun _ hν => hν.1) (subdiagramCount_fiber_finite _))

open Filter in
theorem tendsto_fiber_along_powers_shift_thirty {q : ℕ} (hq : 1 < q) :
    Tendsto (fun e : ℕ => Set.ncard {ν : YoungDiagram | subdiagramCount ν = 30+110*q^e})
      atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨k+3, fun e he => (Nat.le_succ k).trans ?_⟩
  exact subdiagramCount_fiber_ge_of_power_dvd_shift_thirty (pow_pos (by omega) _) hq
    (pow_dvd_pow _ he)

set_option maxRecDepth 10000 in
/-- A nonrectangular parent and one nonrectangular child give a complete
binary split at the larger integer shift 627. -/
theorem exists_exact_binary_refinement_shift_627 (B : ℕ) :
    ∃ m > B, ∃ bP b₀ b₁ : ℕ,
      RowProgressionSeed (extendCol (fromRows [12,12,10,8,6,4,2]).transpose bP) m 627 ∧
      RowProgressionSeed (extendCol (rectangle 1253 2) b₀) (2*m) 627 ∧
      RowProgressionSeed (extendCol (fromRows [12,12,10,8,6,4,2]) b₁) (2*m) (627+m) := by
  let μ := fromRows [12,12,10,8,6,4,2]
  have hμ : 0 < μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by
      simp only [μ,rowLen_fromRows_cons]
      decide))
  have hW : subdiagramCount (dropFirstCol (dropFirstRow μ)) = 2*1938 := by
    dsimp only [μ]
    rw [dropFirstRow_fromRows_cons (by decide), dropFirstCol_fromRows_map,
      subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hU : subdiagramCount (dropFirstRow μ) = 2*1938*2 := by
    dsimp only [μ]
    rw [dropFirstRow_fromRows_cons (by decide), subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hV : subdiagramCount (dropFirstCol μ) = 1938*(2*3+1) := by
    dsimp only [μ]
    rw [dropFirstCol_fromRows_map, subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hC : subdiagramCount μ = 627+2*(1938*(2*3+1)) := by
    dsimp only [μ]
    rw [subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  exact exists_exact_binary_refinement_of_half_integral_arm μ hμ 1938 2 3 627 B
    hW hU hV hC (by decide) (by decide)

set_option maxRecDepth 10000 in
/-- This nonrectangular interior has prime subdiagram count, so the
construction uses normalized scale `d = 1`. -/
theorem exists_complete_refinement_317_shift_75 (M B : ℕ) (hM : 0 < M) (hMp : M.Coprime 317) :
    ∃ m > B, M ∣ m ∧ ∃ bP : ℕ,
      RowProgressionSeed (extendCol (fromRows [5,5,4,4,3,3,3,3,3,2,2]).transpose bP) m 75 ∧
      ∀ i : Fin 317, ∃ ν : YoungDiagram, ∃ q : ℕ, q ∣ 317*m ∧ ¬ q ∣ m ∧
        RowProgressionSeed ν q (75+m*i.val) := by
  let μ := fromRows [5,5,4,4,3,3,3,3,3,2,2]
  have hμ : 0 < μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by
      simp only [μ,rowLen_fromRows_cons]
      decide))
  have hW : subdiagramCount (dropFirstCol (dropFirstRow μ)) = 317*1 := by
    dsimp only [μ]
    rw [dropFirstRow_fromRows_cons (by decide), dropFirstCol_fromRows_map,
      subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hU : subdiagramCount (dropFirstRow μ) = 317*1*4 := by
    dsimp only [μ]
    rw [dropFirstRow_fromRows_cons (by decide), subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hV : subdiagramCount (dropFirstCol μ) = 1*(317*1+265) := by
    dsimp only [μ]
    rw [dropFirstCol_fromRows_map, subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  have hC : subdiagramCount μ = 75+4*(1*(317*1+265)) := by
    dsimp only [μ]
    rw [subdiagramCount_fromRows, ← fastCount_eq]
    decide +kernel
  exact exists_complete_prime_refinement_of_arm_ratios μ hμ (by decide : Nat.Prime 317)
    1 4 1 265 75 M B (by decide) (by decide) hW hU hV hC (by decide) (by decide) hM hMp

end BalancedArmExamples

section IterableRefinements

/-- The finer residue of a compatible profile is one of the ordinary lifts of
its residue at the old modulus. -/
theorem profile_residue_lift (R : ResidueProfile) {m p : ℕ} (hm : 0 < m) (hp : 0 < p) :
    ∃ i : Fin p, R.value (m*p) = R.value m + m*i.val := by
  have hv := R.value_lt (m*p) (Nat.mul_pos hm hp)
  let i := R.value (m*p)/m
  have hi : i < p := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [mul_comm] using hv)
  have hres := R.compatible (Nat.mul_pos hm hp) hm (dvd_mul_right m p)
  refine ⟨⟨i,hi⟩,?_⟩
  exact (Nat.mod_add_div (R.value (m*p)) m).symm.trans (by rw [hres])

/-- Along a fixed compatible profile, it suffices to find one successive
modulus with a new matching tail at each step. -/
theorem infinite_restricted_matches_of_profile_refinements
    (D : ℕ → ℕ → Prop) (P : YoungDiagram → Prop) (R : ResidueProfile)
    (hinit : ∃ m : ℕ, 0 < m ∧ D m (R.value m))
    (hstep : ∀ m : ℕ, 0 < m → D m (R.value m) →
      ∃ M : ℕ, 0 < M ∧ m ∣ M ∧ D M (R.value M) ∧
        ∃ τ : YoungDiagram, P τ ∧ subdiagramCount τ ∣ M ∧ ¬subdiagramCount τ ∣ m ∧
          tailMatches τ (R.value M)) :
    {τ : YoungDiagram | P τ ∧ profileMatches R τ}.Infinite := by
  classical
  by_contra! hf
  have hbuild (k : ℕ) : ∃ m : ℕ, 0 < m ∧ D m (R.value m) ∧
      ∃ T : Finset YoungDiagram, T.card = k ∧ ∀ τ ∈ T,
        subdiagramCount τ ∣ m ∧ P τ ∧ profileMatches R τ := by
    induction k with
    | zero =>
      obtain ⟨m,hm,hD⟩ := hinit
      exact ⟨m,hm,hD,∅,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨m,hm,hD,T,hT,hseed⟩ := ih
      obtain ⟨M,hM,hmM,hDM,τ,hP,hτ,hnew,hmatch⟩ := hstep m hm hD
      have hnot : τ ∉ T := fun he => hnew (hseed τ he).1
      refine ⟨M,hM,hDM,insert τ T,by rw [Finset.card_insert_of_notMem hnot,hT],?_⟩
      intro σ hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ
      · refine ⟨hτ,hP,?_⟩
        change tailBase σ % subdiagramCount σ = R.value (subdiagramCount σ)
        change tailBase σ % subdiagramCount σ = R.value M % subdiagramCount σ at hmatch
        exact hmatch.trans (R.compatible hM (count_pos σ) hτ)
      · exact ⟨(hseed σ hσ).1.trans hmM,(hseed σ hσ).2⟩
  obtain ⟨m,_,_,T,hT,hseed⟩ := hbuild (hf.toFinset.card+1)
  have hsub : T ⊆ hf.toFinset := fun τ hτ => (Set.Finite.mem_toFinset hf).mpr (hseed τ hτ).2
  have hh := Finset.card_le_card hsub
  omega

private theorem infinite_restricted_matches_of_iterable_complete_refinements
    (D : ℕ → ℕ → Prop) (P : YoungDiagram → Prop) (R : ResidueProfile)
    (hinit : ∃ m : ℕ, 0 < m ∧ D m (R.value m))
    (hstep : ∀ m r : ℕ, 0 < m → r < m → D m r →
      ∃ p : ℕ, 1 < p ∧ ∀ i : Fin p, D (m*p) (r+m*i.val) ∧
        ∃ τ : YoungDiagram, P τ ∧ subdiagramCount τ ∣ m*p ∧ ¬ subdiagramCount τ ∣ m ∧
          tailMatches τ (r+m*i.val)) :
    {τ : YoungDiagram | P τ ∧ profileMatches R τ}.Infinite := by
  apply infinite_restricted_matches_of_profile_refinements D P R hinit
  intro m hm hD
  obtain ⟨p,hp,hlifts⟩ := hstep m (R.value m) hm (R.value_lt _ hm) hD
  obtain ⟨i,hi⟩ := profile_residue_lift R hm (by omega : 0 < p)
  refine ⟨m*p,Nat.mul_pos hm (by omega),dvd_mul_right _ _,?_⟩
  rw [hi]
  exact hlifts i

/-- Iterating complete refinements gives infinitely many matched tails. A new tail's period
may be any divisor of the larger modulus that did not divide the old one. -/
theorem infinite_matches_of_iterable_complete_refinements (D : ℕ → ℕ → Prop)
    (hinit : ∀ R : ResidueProfile, ∃ m : ℕ, 0 < m ∧ D m (R.value m))
    (hstep : ∀ m r : ℕ, 0 < m → r < m → D m r →
      ∃ p : ℕ, 1 < p ∧ ∀ i : Fin p, D (m*p) (r+m*i.val) ∧
        ∃ τ : YoungDiagram, subdiagramCount τ ∣ m*p ∧ ¬ subdiagramCount τ ∣ m ∧
          tailMatches τ (r+m*i.val)) :
    ∀ R : ResidueProfile, {τ : YoungDiagram | profileMatches R τ}.Infinite := by
  intro R
  simpa only [true_and] using infinite_restricted_matches_of_iterable_complete_refinements
    D (fun _ => True) R (hinit R) (fun m r hm hr hD => by
      obtain ⟨p,hp,hlifts⟩ := hstep m r hm hr hD
      refine ⟨p,hp,fun i => ?_⟩
      obtain ⟨hDi,τ,hτ,hnew,hmatch⟩ := hlifts i
      exact ⟨hDi,τ,trivial,hτ,hnew,hmatch⟩)

/-- Every nonempty family of cylinders closed under complete refinements
requires arbitrarily large normalized covariance shifts among the new tails. -/
theorem no_iterable_complete_refinements_of_bounded_covariance
    (B : ℕ) (D : ℕ → ℕ → Prop) {m r : ℕ} (hm : 0 < m) (hr : r < m) (hD : D m r) :
    ¬ (∀ M s : ℕ, 0 < M → s < M → D M s →
      ∃ p : ℕ, 1 < p ∧ ∀ i : Fin p, D (M*p) (s+M*i.val) ∧
        ∃ τ : YoungDiagram, rowColumnCovarianceNumerator (dropFirstCol τ).transpose ≤
          (B:ℤ)*subdiagramCount (dropFirstCol τ) ∧ subdiagramCount τ ∣ M*p ∧
          ¬ subdiagramCount τ ∣ M ∧ tailMatches τ (s+M*i.val)) := by
  intro hstep
  let n := r+m*(B+1)
  have hn : B < n := by
    have h := Nat.le_mul_of_pos_left (B+1) hm
    dsimp only [n]
    omega
  let R := integerResidueProfile n
  have hres : R.value m = r := by
    change ((n:ℤ) % (m:ℤ)).toNat = r
    rw [← Int.natCast_mod, Int.toNat_natCast]
    have hmod : n ≡ r [MOD m] := by
      simpa only [n,mul_comm m (B+1)] using modEq_add_mul_right r (B+1) m
    exact (show n % m = r % m from hmod).trans (Nat.mod_eq_of_lt hr)
  let P (τ : YoungDiagram) : Prop := rowColumnCovarianceNumerator (dropFirstCol τ).transpose ≤
    (B:ℤ)*subdiagramCount (dropFirstCol τ)
  have hInf := infinite_restricted_matches_of_iterable_complete_refinements
    D P R ⟨m,hm,hres.symm ▸ hD⟩ hstep
  apply hInf (finite_tail_matches_of_bounded_covariance hn |>.subset ?_)
  intro τ hτ
  exact ⟨hτ.1, Int.natCast_modEq_iff.mp ((profileMatches_integer_iff _ _).mp hτ.2)⟩


/-- No complete refinement rule on a nonempty family of cylinders can keep
both the multiplier prime support and the new tails' Durfee ranks bounded. -/
theorem no_iterable_complete_refinements_of_smooth_bounded_rank
    (d : ℕ) (T : Finset ℕ) (D : ℕ → ℕ → Prop) {m r : ℕ}
    (hm : 0 < m) (hr : r < m) (hD : D m r) :
    ¬ (∀ M s : ℕ, 0 < M → s < M → D M s →
      ∃ p : ℕ, 1 < p ∧ p.primeFactors ⊆ T ∧ ∀ i : Fin p, D (M*p) (s+M*i.val) ∧
        ∃ τ : YoungDiagram, durfeeRank τ ≤ d ∧ subdiagramCount τ ∣ M*p ∧
          ¬ subdiagramCount τ ∣ M ∧ tailMatches τ (s+M*i.val)) := by
  classical
  intro hstep
  let U := m.primeFactors ∪ T
  obtain ⟨R,hres,hfinite⟩ := exists_profile_finitely_many_smooth_matches_at_bounded_durfee_rank m r hm
  rw [Nat.mod_eq_of_lt hr] at hres
  let D' (M s : ℕ) := D M s ∧ M.primeFactors ⊆ U
  let P (τ : YoungDiagram) := durfeeRank τ ≤ d ∧ (subdiagramCount τ).primeFactors ⊆ U
  have hinit : D' m (R.value m) := ⟨hres.symm ▸ hD,Finset.subset_union_left⟩
  have hf : {τ : YoungDiagram | P τ ∧ profileMatches R τ}.Finite := by
    simpa only [P,and_assoc] using hfinite d U
  apply (infinite_restricted_matches_of_iterable_complete_refinements
    D' P R ⟨m,hm,hinit⟩ ?_) hf
  intro M s hM hs hDs
  obtain ⟨p,hp,hT,hchildren⟩ := hstep M s hM hs hDs.1
  have hMp : 0 < M*p := Nat.mul_pos hM (by omega)
  have hsub : (M*p).primeFactors ⊆ U := by
    rw [Nat.primeFactors_mul hM.ne' (by omega : p ≠ 0)]
    exact Finset.union_subset hDs.2 (hT.trans Finset.subset_union_right)
  refine ⟨p,hp,?_⟩
  intro i
  obtain ⟨hDi,τ,hrank,hτ,hnew,hmatch⟩ := hchildren i
  have hpτ := (Nat.primeFactors_mono hτ hMp.ne').trans hsub
  exact ⟨⟨hDi,hsub⟩,τ,⟨hrank,hpτ⟩,hτ,hnew,hmatch⟩


private theorem exists_profile_unit_on_support_finitely_many_smooth_rank_matches
    (d : ℕ) (T : Finset ℕ) {m r : ℕ} (hm : 0 < m) (hr : r.Coprime m) :
    ∃ R : ResidueProfile, R.value m = r % m ∧
      (∀ M : ℕ, 0 < M → M.primeFactors ⊆ m.primeFactors ∪ T → (R.value M).Coprime M) ∧
      {τ : YoungDiagram | durfeeRank τ ≤ d ∧
        (subdiagramCount τ).primeFactors ⊆ m.primeFactors ∪ T ∧ profileMatches R τ}.Finite := by
  classical
  let U := T.filter (fun p => p.Prime ∧ ¬p ∣ m)
  let A := ∏ p ∈ U, p
  have hA : 0 < A := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hcop : m.Coprime A := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2.2).symm
  let C := Nat.chineseRemainder hcop r 1
  have hpos : 0 < m*A := Nat.mul_pos hm hA
  have hz : C.val.Coprime (m*A) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_modEq_right C.property.1 hr,
      coprime_of_modEq_right C.property.2 (Nat.coprime_one_left _)⟩
  obtain ⟨R,hR,hfinite⟩ := exists_profile_finitely_many_smooth_matches_at_bounded_durfee_rank
    (m*A) C.val hpos
  have hRz : R.value (m*A) ≡ C.val [MOD m*A] := by
    rw [hR]
    exact Nat.mod_modEq _ _
  have hRL : (R.value (m*A)).Coprime (m*A) := coprime_of_modEq_right hRz hz
  have hRm : R.value m ≡ r [MOD m] := by
    let h := profile_value_modEq_of_dvd R hpos hm (dvd_mul_right m A)
    exact h.symm.trans (hRz.of_mul_right A |>.trans C.property.1)
  have hrm : R.value m = r%m := (Nat.mod_eq_of_lt (R.value_lt m hm)).symm.trans hRm
  refine ⟨R,hrm,?_,hfinite d (m.primeFactors ∪ T)⟩
  intro M hM hsub
  by_contra hn
  obtain ⟨p,hp,hpv,hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hpL : p ∣ m*A := by
    by_cases hpm : p ∣ m
    · exact hpm.trans (dvd_mul_right _ _)
    · rcases Finset.mem_union.mp (hsub (hp.mem_primeFactors hpM hM.ne')) with hmem | hmem
      · exact (hpm (Nat.dvd_of_mem_primeFactors hmem)).elim
      · have hpU : p ∈ U := Finset.mem_filter.mpr ⟨hmem,hp,hpm⟩
        exact (Finset.dvd_prod_of_mem id hpU).trans (dvd_mul_left _ _)
  have hmod : R.value (m*A) ≡ R.value M [MOD p] :=
    (profile_value_modEq_of_dvd R hpos hp.pos hpL).trans
      (profile_value_modEq_of_dvd R hM hp.pos hpM).symm
  have hd := Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hpv))
  exact hp.not_dvd_one (hRL.gcd_eq_one ▸ Nat.dvd_gcd hd hpL)

/-- Even if a complete refinement rule only has to handle reduced lifts, it
cannot use a fixed finite set of multiplier primes and a fixed Durfee rank bound. -/
theorem no_iterable_unit_refinements_of_smooth_bounded_rank
    (d : ℕ) (T : Finset ℕ) (D : ℕ → ℕ → Prop) {m r : ℕ}
    (hm : 0 < m) (hr : r < m) (hrm : r.Coprime m) (hD : D m r) :
    ¬ (∀ M s : ℕ, 0 < M → s < M → s.Coprime M → D M s →
      ∃ p : ℕ, 1 < p ∧ p.primeFactors ⊆ T ∧
        ∀ i : Fin p, (s+M*i.val).Coprime (M*p) → D (M*p) (s+M*i.val) ∧
          ∃ τ : YoungDiagram, durfeeRank τ ≤ d ∧ subdiagramCount τ ∣ M*p ∧
            ¬subdiagramCount τ ∣ M ∧ tailMatches τ (s+M*i.val)) := by
  classical
  intro hstep
  let U := m.primeFactors ∪ T
  obtain ⟨R,hres,hcop,hfinite⟩ :=
    exists_profile_unit_on_support_finitely_many_smooth_rank_matches d T hm hrm
  rw [Nat.mod_eq_of_lt hr] at hres
  let D' (M s : ℕ) := D M s ∧ M.primeFactors ⊆ U
  let P (τ : YoungDiagram) := durfeeRank τ ≤ d ∧ (subdiagramCount τ).primeFactors ⊆ U
  have hinit : D' m (R.value m) := ⟨hres.symm ▸ hD,Finset.subset_union_left⟩
  have hf : {τ : YoungDiagram | P τ ∧ profileMatches R τ}.Finite := by
    simpa only [P,and_assoc] using hfinite
  apply (infinite_restricted_matches_of_profile_refinements D' P R ⟨m,hm,hinit⟩ ?_) hf
  intro M hM hDs
  obtain ⟨p,hp,hT,hchildren⟩ := hstep M (R.value M) hM (R.value_lt _ hM)
    (hcop M hM hDs.2) hDs.1
  have hp₀ : 0 < p := by omega
  have hMp : 0 < M*p := Nat.mul_pos hM hp₀
  have hsub : (M*p).primeFactors ⊆ U := by
    rw [Nat.primeFactors_mul hM.ne' hp₀.ne']
    exact Finset.union_subset hDs.2 (hT.trans Finset.subset_union_right)
  obtain ⟨i,hi⟩ := profile_residue_lift R hM hp₀
  obtain ⟨hDi,τ,hrank,hτ,hnew,hmatch⟩ := hchildren i (hi ▸ hcop _ hMp hsub)
  have hpτ := (Nat.primeFactors_mono hτ hMp.ne').trans hsub
  refine ⟨M*p,hMp,dvd_mul_right _ _,?_⟩
  rw [hi]
  exact ⟨⟨hDi,hsub⟩,τ,⟨hrank,hpτ⟩,hτ,hnew,hmatch⟩

/-- A finite cover above any desired multiplicity supplies complete local
refinements of every old cylinder. The new periods may be proper divisors of
the refinement modulus. -/
theorem complete_refinement_of_tail_covers
    (hcover : ∀ k : ℕ, ∃ T : Finset YoungDiagram,
      ∀ n : ℕ, k ≤ Set.ncard {τ | τ ∈ T ∧ tailMatches τ n}) (m r : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, 1 < p ∧ ∀ i : Fin p,
      ∃ τ : YoungDiagram, subdiagramCount τ ∣ m*p ∧ ¬ subdiagramCount τ ∣ m ∧
        tailMatches τ (r+m*i.val) := by
  classical
  let F := (Finset.range (m+1)).biUnion fun u => (subdiagramCount_fiber_finite u).toFinset
  obtain ⟨T,hT⟩ := hcover (F.card+1)
  let P := ∏ τ ∈ T, subdiagramCount τ
  let p := 2*P
  have hp : 1 < p := by
    have hP : 0 < P := Finset.prod_pos (fun τ _ => count_pos τ)
    dsimp only [p]
    omega
  refine ⟨p,hp,?_⟩
  intro i
  let n := r+m*i.val
  have hnew : ∃ τ ∈ T, tailMatches τ n ∧ ¬ subdiagramCount τ ∣ m := by
    by_contra! hef
    have hsub : {τ | τ ∈ T ∧ tailMatches τ n} ⊆ (F : Set YoungDiagram) := by
      rintro τ ⟨hτ,ht⟩
      have he := hef τ hτ ht
      have hc := Nat.le_of_dvd hm he
      apply Finset.mem_biUnion.mpr
      exact ⟨subdiagramCount τ,Finset.mem_range.mpr (by omega),
        (Set.Finite.mem_toFinset _).mpr rfl⟩
    have ha := Set.ncard_le_ncard hsub F.finite_toSet
    rw [Set.ncard_coe_finset] at ha
    exact (Nat.not_succ_le_self _) ((hT n).trans ha)
  obtain ⟨τ,hτ,hn,hnot⟩ := hnew
  have hprod : subdiagramCount τ ∣ P := Finset.dvd_prod_of_mem subdiagramCount hτ
  exact ⟨τ,hprod.trans (dvd_mul_left _ _ |>.trans (dvd_mul_left _ _)),hnot,hn⟩

/-- A complete local refinement at every cylinder is equivalent to finite
covers of every multiplicity. In this criterion a branch only needs a new
period dividing the refinement modulus, without requiring exact equality. -/
theorem all_tail_covers_iff_complete_local_refinements :
    (∀ k : ℕ, ∃ T : Finset YoungDiagram, ∀ n : ℕ,
      k ≤ Set.ncard {τ | τ ∈ T ∧ tailMatches τ n}) ↔
    ∀ m r : ℕ, 0 < m → r < m → ∃ p : ℕ, 1 < p ∧ ∀ i : Fin p,
      ∃ τ : YoungDiagram, subdiagramCount τ ∣ m*p ∧ ¬ subdiagramCount τ ∣ m ∧
        tailMatches τ (r+m*i.val) := by
  constructor
  · exact fun h m r hm _ => complete_refinement_of_tail_covers h m r hm
  · intro hstep
    apply all_tail_covers_iff_infinite_profile_matches.mpr
    apply infinite_matches_of_iterable_complete_refinements (fun _ _ => True)
    · exact fun _ => ⟨1,by decide,trivial⟩
    · intro m r hm hr _
      obtain ⟨p,hp,h⟩ := hstep m r hm hr
      exact ⟨p,hp,fun i => ⟨trivial,h i⟩⟩

end IterableRefinements

section FiveLevelCover

private def fiveLevelFamilies : List Family := [
  ⟨[2, 2, 2, 2, 2], 7, 133, 21⟩,
  ⟨[1], 3, 7, 2⟩,
  ⟨[4, 2], 4, 31, 12⟩,
  ⟨[4, 1], 4, 25, 9⟩,
  ⟨[2, 2, 1, 1, 1], 7, 97, 15⟩,
  ⟨[7, 5, 5], 7, 301, 98⟩,
  ⟨[6, 6, 1], 6, 140, 49⟩,
  ⟨([6] ++ List.replicate 7 1), 10, 371, 49⟩,
  ⟨[9, 6], 9, 210, 49⟩,
  ⟨[48], 48, 1225, 49⟩,
  ⟨[13, 13, 1], 13, 1015, 196⟩,
  ⟨[10, 2, 1], 10, 266, 49⟩,
  ⟨[2, 1], 4, 19, 5⟩,
  ⟨[1, 1, 1, 1], 6, 31, 5⟩,
  ⟨[10, 3, 3, 3], 10, 861, 175⟩,
  ⟨[3, 2, 2, 2], 6, 121, 25⟩,
  ⟨[6, 6, 6, 2], 6, 406, 175⟩,
  ⟨[6, 1, 1, 1], 6, 91, 25⟩,
  ⟨List.replicate 24 1, 26, 651, 25⟩,
  ⟨([3, 3, 3, 3] ++ List.replicate 7 1), 13, 1603, 140⟩,
  ⟨[4], 4, 15, 5⟩,
  ⟨[4, 2, 1, 1, 1, 1], 8, 255, 40⟩,
  ⟨[7, 2, 2], 7, 155, 40⟩,
  ⟨[3, 2], 4, 28, 9⟩,
  ⟨[4, 2, 2, 1, 1, 1, 1, 1], 10, 595, 72⟩,
  ⟨([3] ++ List.replicate 10 2), 13, 1675, 144⟩,
  ⟨[5, 1, 1], 5, 51, 16⟩,
  ⟨([3, 2, 2] ++ List.replicate 8 1), 13, 847, 72⟩,
  ⟨([4, 2] ++ List.replicate 6 1), 10, 451, 54⟩,
  ⟨[5, 3, 1, 1, 1], 7, 253, 54⟩,
  ⟨[9, 2], 9, 136, 27⟩,
  ⟨[5, 3, 3, 3, 3], 7, 553, 126⟩,
  ⟨[2, 2, 2, 2, 1, 1, 1, 1, 1], 11, 411, 40⟩,
  ⟨([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] ++ List.replicate 14 1), 31, 10831, 360⟩,
  ⟨[1, 1, 1], 5, 21, 4⟩,
  ⟨List.replicate 7 1, 9, 73, 8⟩,
  ⟨List.replicate 15 1, 17, 273, 16⟩,
  ⟨[5, 3, 2, 2, 2], 7, 433, 96⟩,
  ⟨List.replicate 31 1, 33, 1057, 32⟩,
  ⟨[16, 2], 16, 409, 48⟩,
  ⟨[8, 2], 8, 109, 24⟩,
  ⟨[41, 14, 1], 41, 18277, 1008⟩,
  ⟨[4, 2, 2, 2, 1], 7, 253, 48⟩,
  ⟨[2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 13, 877, 72⟩,
  ⟨([7] ++ List.replicate 13 1), 16, 1291, 99⟩,
  ⟨[4, 2, 1, 1, 1], 7, 178, 33⟩,
  ⟨[10], 10, 66, 11⟩,
  ⟨[4, 2, 2], 5, 75, 22⟩,
  ⟨[2, 1, 1, 1, 1], 7, 73, 11⟩,
  ⟨[5, 2, 2, 2, 2], 7, 313, 66⟩,
  ⟨[5, 1], 5, 36, 11⟩,
  ⟨List.replicate 10 1, 12, 133, 11⟩,
  ⟨[8, 7, 6], 8, 483, 154⟩,
  ⟨([4] ++ List.replicate 7 1), 10, 283, 33⟩,
  ⟨[10, 9, 3], 10, 787, 198⟩,
  ⟨[2, 2], 4, 22, 6⟩,
  ⟨[6, 6], 6, 84, 28⟩,
  ⟨[7], 7, 36, 8⟩,
  ⟨([3, 2] ++ List.replicate 9 1), 13, 640, 54⟩,
  ⟨([7, 2] ++ List.replicate 15 1), 19, 3412, 216⟩,
  ⟨([20, 3] ++ List.replicate 6 1), 20, 4228, 420⟩,
  ⟨[3, 1, 1], 5, 42, 10⟩,
  ⟨[7, 1, 1, 1, 1], 7, 148, 36⟩,
  ⟨([5, 3] ++ List.replicate 6 1), 10, 688, 90⟩,
  ⟨([3, 2, 2, 2, 2] ++ List.replicate 12 1), 19, 2968, 168⟩,
  ⟨[11, 3, 3, 3, 3], 11, 1792, 336⟩,
  ⟨[31], 31, 528, 32⟩,
  ⟨[10, 7, 6], 10, 896, 224⟩,
  ⟨[15], 15, 136, 16⟩,
  ⟨[3], 3, 10, 4⟩,
  ⟨[3, 2, 1, 1, 1], 7, 142, 24⟩,
  ⟨[18, 6], 18, 966, 112⟩,
  ⟨[7, 2, 2, 2, 2], 7, 358, 96⟩,
  ⟨[13, 7, 1, 1], 13, 1302, 224⟩,
  ⟨[3, 3, 1], 5, 62, 16⟩,
  ⟨[23, 3, 3, 2, 2], 23, 7630, 672⟩,
  ⟨[34, 6], 34, 3710, 224⟩,
  ⟨([2, 2] ++ List.replicate 6 1), 10, 226, 24⟩,
  ⟨([3, 3, 3, 3, 3, 2, 2, 2, 2] ++ List.replicate 8 1), 19, 9674, 560⟩,
  ⟨[3, 1, 1, 1, 1], 7, 98, 16⟩,
  ⟨[27, 2, 1, 1, 1], 27, 3322, 240⟩,
  ⟨[14, 14, 6], 14, 2730, 560⟩,
  ⟨[4, 4, 4, 4, 1, 1], 8, 798, 140⟩,
  ⟨[4, 4, 4, 4, 4, 2, 2, 2, 2], 11, 4746, 560⟩]

private def fiveLevelFactor : ℕ → ℕ → ℕ
  | 21, 7 => 2
  | 42, 7 => 2
  | 84, 7 => 3
  | 252, 7 => 5
  | 1260, 7 => 7
  | 1260, 259 => 7
  | 1260, 511 => 5
  | 1260, 763 => 7
  | 1260, 1015 => 2
  | 252, 91 => 2
  | 504, 91 => 2
  | 504, 343 => 3
  | 252, 175 => 5
  | 1260, 175 => 2
  | 1260, 427 => 7
  | 1260, 679 => 7
  | 1260, 931 => 2
  | 1260, 1183 => 7
  | 84, 49 => 2
  | 168, 49 => 2
  | 336, 49 => 2
  | 336, 217 => 3
  | 168, 133 => 3
  | 504, 133 => 2
  | 504, 301 => 11
  | 504, 469 => 3
  | 42, 28 => 2
  | 84, 28 => 2
  | 168, 28 => 3
  | 504, 28 => 3
  | 504, 196 => 5
  | 504, 364 => 5
  | 168, 112 => 2
  | 336, 112 => 2
  | 336, 280 => 3
  | 84, 70 => 2
  | 168, 70 => 2
  | 336, 70 => 2
  | 336, 238 => 2
  | 168, 154 => 5
  | 840, 154 => 2
  | 840, 322 => 2
  | 840, 490 => 2
  | 840, 658 => 3
  | 840, 826 => 2
  | _, _ => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem fiveLevelCover_check :
    checkCover fiveLevelFamilies 6 fiveLevelFactor 5 21 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem fiveLevelCover_valid :
    (seed :: fiveLevelFamilies).all (fun f => decide (f.Valid 18277)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem fiveLevelCover_distinct :
    ((seed :: fiveLevelFamilies).map (fun f => (fromRows f.rows).cells)).Nodup := by decide +kernel

/-- A five-level exact refinement gives fourteen witnesses on the class seven modulo twenty-one. -/
theorem fourteen_le_subdiagramCount_fiber_seven_mod_twentyone {n : ℕ}
    (hn : 18277 ≤ n) (hmod : n % 21 = 7) :
    14 ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} := by
  have hc : checkCover fiveLevelFamilies 6 fiveLevelFactor 5 21 (n%21) = true := by
    rw [hmod]
    exact fiveLevelCover_check
  have hcoverage := checkCover_sound fiveLevelFamilies 6 fiveLevelFactor n 5 21 (by decide) hc
  have hvalid (f : Family) (hf : f ∈ seed :: fiveLevelFamilies) : Family.Valid 18277 f :=
    of_decide_eq_true (List.all_eq_true.mp fiveLevelCover_valid f hf)
  have hl := count_le_subdiagramCount_fiber hn hvalid fiveLevelCover_distinct
  omega

end FiveLevelCover


section DyadicHookPeriods

private theorem hookDiagram_transpose (w h : ℕ) (hw : 1 ≤ w) :
    (hookDiagram w h hw).transpose = hookDiagram (h+1) (w-1) (by omega) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk]
  cases i <;> cases j <;> simp [hookDiagram, mem_oneColumn_iff] <;> omega

private theorem rowColumnMoment_hook (w h : ℕ) (hw : 1 ≤ w) :
    4 * rowColumnMoment (hookDiagram w h hw) = w*(w+1)*(h+1)*(h+2) := by
  classical
  let σ := oneColumn h
  let μ := hookDiagram w h hw
  let capSub (k : Fin (w+1)) := Set.Iic (capWidth k.val σ)
  let : Fintype (Set.Iic μ) := (subdiagrams_finite _).fintype
  let (k : Fin (w+1)) : Fintype (capSub k) := (subdiagrams_finite _).fintype
  let E : Set.Iic μ ≃ Σ k, capSub k :=
    subdiagrams_prependRow_equiv σ ((oneColumn_width_le h).trans hw)
  let f (ν : Set.Iic μ) := ν.val.rowLen 0 * ν.val.colLen 0
  let g (p : Σ k, capSub k) := p.1.val * (p.2.val.colLen 0 + 1)
  let A := firstRowSum σ.transpose + subdiagramCount σ
  have hsum : rowColumnMoment μ = (∑ k ∈ Finset.range (w+1), k) * A := by
    calc
      _ = ∑ ν : Set.Iic μ, f ν :=
        Finset.sum_subtype _ (fun _ => mem_subdiagramFinset) _
      _ = ∑ p : Σ k, capSub k, g p := by
        refine (Fintype.sum_equiv E.symm g f ?_).symm
        intro p
        let hp := (le_capWidth_iff.mp p.2.property).2
        change p.1.val * (p.2.val.colLen 0 + 1) =
          (prependRow p.1.val p.2.val hp).rowLen 0 * (prependRow p.1.val p.2.val hp).colLen 0
        rw [rowLen_prependRow]
        by_cases hk : p.1.val = 0
        · simp [hk]
        · rw [mixedMoment_colLen_prependRow _ _ (Nat.pos_of_ne_zero hk)]
      _ = ∑ k ∈ Finset.range (w+1), ∑ ν ∈ subdiagramFinset (capWidth k σ), k * (ν.colLen 0 + 1) := by
        rw [Fintype.sum_sigma g, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k _
        exact (Finset.sum_subtype (subdiagramFinset (capWidth k.val σ))
          (fun _ => mem_subdiagramFinset) (fun ν : YoungDiagram => k.val * (ν.colLen 0 + 1))).symm
      _ = ∑ k ∈ Finset.range (w+1), k * A := by
        apply Finset.sum_congr rfl
        intro k _
        cases k with
        | zero => simp
        | succ k =>
          rw [capWidth_eq_self ((oneColumn_width_le h).trans (Nat.succ_le_succ (Nat.zero_le k))),
            ← Finset.mul_sum]
          dsimp only [A]
          rw [firstRowSum_transpose, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, mul_one, card_subdiagramFinset]
          rfl
      _ = _ := by rw [Finset.sum_mul]
  have ht : 2 * firstRowSum σ.transpose = h * (h + 1) := by
    rw [show σ.transpose = fromRows [h] by simp [σ, oneColumn], fromRows, firstRowSum_prependRow]
    simp only [fromRows, capWidth_bot, subdiagramCount_bot, mul_one, mul_comm 2]
    rw [Finset.sum_range_id_mul_two]
    simp only [Nat.add_sub_cancel, mul_comm]
  have hA : 2*A = (h+1)*(h+2) := by
    have hc : subdiagramCount σ = h+1 := oneColumn_count h
    dsimp only [A]
    rw [mul_add,ht,hc]
    ring
  change 4 * rowColumnMoment μ = _
  calc
    _ = ((∑ k ∈ Finset.range (w+1), k) * 2) * (2 * A) := by rw [hsum]; ring
    _ = _ := by rw [Finset.sum_range_id_mul_two,Nat.add_sub_cancel,hA]; ring


private theorem exists_dyadic_hook_parameter (e r : ℕ) (hr : Odd r) :
    ∃ t : ℕ, 0 < t ∧ 24*t^2-1 ≡ (6*t-1)*r [MOD 2^e] := by
  obtain ⟨R, hR⟩ := hr
  let C := 3*r*(2^(e+1)-1)
  have hC : C + 3*r = 3*r*2^(e+1) := by
    have hpos : 1 ≤ (2:ℕ)^(e+1) := Nat.one_le_pow _ _ (by decide)
    dsimp only [C]
    conv_lhs => arg 2; rw [← Nat.mul_one (3*r)]
    rw [← Nat.mul_add, Nat.sub_add_cancel hpos]
  have hcop : C.Coprime 2 := by
    apply Nat.Coprime.symm
    apply (Nat.prime_two.coprime_iff_not_dvd).mpr
    intro hdvd
    have heven : 2 ∣ C + 3*r := by
      rw [hC, pow_succ']
      exact Nat.dvd_mul_left_of_dvd (dvd_mul_right 2 _) _
    have h : 2 ∣ 3*r := by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub heven hdvd
    omega
  let F (t : ℕ) := 12*t^2+C*t+R
  have hstep (a b k : ℕ) : F (a+b*2^k) ≡ F a+(C*b)*2^k [MOD 2^(k+1)] := by
    let x := b*2^k
    have hx : (12:ℕ)*x ≡ 0 [MOD 2^(k+1)] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      refine ⟨6*b, ?_⟩
      rw [pow_succ]
      dsimp only [x]
      ring
    calc
      F (a+b*2^k) = F a+(C*b)*2^k+(12*x)*(2*a+x) := by dsimp only [F,x]; ring
      _ ≡ F a+(C*b)*2^k [MOD 2^(k+1)] := by
        simpa only [zero_mul,add_zero] using (hx.mul_right (2*a+x)).add_left (F a+(C*b)*2^k)
  obtain ⟨a,_,ha⟩ := exists_bounded_modEq_of_unit_digit_step 2 C (by decide) hcop
    F (fun _ => 0) hstep (fun _ _ _ => Nat.ModEq.refl _) e
  let t := a+2^e
  have ht : 0 < t := by dsimp only [t]; positivity
  have htd : F t ≡ 0 [MOD 2^e] := by
    have hs := (hstep a 1 e).of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ e))
    have heq : a+1*2^e = t := by dsimp only [t]; rw [one_mul]
    rw [heq, mul_one] at hs
    exact hs.trans ((modEq_add_mul_right _ _ _).trans ha)
  have hsum : C*t+3*r*t ≡ 0 [MOD 2^e] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [← add_mul, hC, pow_succ]
    exact ⟨3*r*2*t, by ring⟩
  have hreorder : F t + 3*r*t = (12*t^2+R)+(C*t+3*r*t) := by dsimp only [F]; ring
  have hsol : 12*t^2+R ≡ 3*r*t [MOD 2^e] := by
    have h := htd.add_right (3*r*t)
    rw [hreorder, zero_add] at h
    have hz : (12*t^2+R)+(C*t+3*r*t) ≡ 12*t^2+R [MOD 2^e] := by
      simpa only [add_zero] using hsum.add_left (12*t^2+R)
    exact hz.symm.trans h
  have hleft : 2*(12*t^2+R) = (24*t^2-1)+r := by
    have hn : 1 ≤ 24*t^2 := Nat.succ_le_of_lt (by positivity)
    omega
  have hright : 2*(3*r*t) = (6*t-1)*r+r := by
    conv_rhs => arg 2; rw [← Nat.one_mul r]
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 1 ≤ 6*t)]
    ring
  have he : (24*t^2-1)+r ≡ (6*t-1)*r+r [MOD 2^(e+1)] := by
    rw [← hleft, ← hright, pow_succ']
    exact hsol.mul_left' 2
  exact ⟨t,ht,(Nat.ModEq.add_right_cancel' r he).of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ e))⟩

/-- The hook with first row of length three and `4*t-2` rows below it. -/
def dyadicHook (t : ℕ) : YoungDiagram := hookDiagram 3 (4*t-2) (by decide)

private theorem dyadicHook_primary_data {t : ℕ} (ht : 0 < t) :
    let σ := dyadicHook t
    let d := 6*t-1
    let s := 3*(4*t-1)
    (2:ℕ).Coprime d ∧ subdiagramCount σ = 2^1*d ∧ firstRowSum σ = 2^1*s ∧
      2^1 ∣ firstRowSum σ.transpose ∧ d ∣ 2^0+s ∧
      (d:ℤ)*((rowColumnMoment σ:ℤ)+1) - (s:ℤ)*firstRowSum σ.transpose =
        ((24*t^2-1:ℕ):ℤ) := by
  dsimp only
  let σ := dyadicHook t
  let y := 4*t-1
  let d := 6*t-1
  let s := 3*y
  have hy : (4*t-2)+1 = y := by dsimp only [y]; omega
  have hyt : y+1 = 4*t := by dsimp only [y]; omega
  have hd : d+1 = 6*t := by dsimp only [d]; omega
  have hodd : (2:ℕ).Coprime d := Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp only [d]; omega)
  obtain ⟨hL,hS⟩ := hookDiagram_moments 3 (4*t-2) (by decide)
  change subdiagramCount σ = 1+3*((4*t-2)+1) at hL
  change 2*firstRowSum σ = ((4*t-2)+1)*3*(3+1) at hS
  rw [hy] at hL hS
  have hL' : subdiagramCount σ = 2^1*d := by dsimp only [d,y] at *; omega
  have hS' : firstRowSum σ = 2^1*s := by dsimp only [s]; omega
  have hA : firstRowSum σ.transpose = 6*t*y := by
    have he : σ.transpose = hookDiagram y 2 (by omega) := by
      change (hookDiagram 3 (4*t-2) (by decide)).transpose = _
      simpa only [hy] using hookDiagram_transpose 3 (4*t-2) (by decide)
    have hm := (hookDiagram_moments y 2 (by omega)).2
    rw [he]
    norm_num at hm
    rw [hyt] at hm
    nlinarith only [hm]
  have hB : rowColumnMoment σ = 12*t*y := by
    have hm := rowColumnMoment_hook 3 (4*t-2) (by decide)
    change 4 * rowColumnMoment σ = 3*(3+1)*((4*t-2)+1)*((4*t-2)+2) at hm
    rw [hy,show (4*t-2)+2 = 4*t by omega] at hm
    nlinarith only [hm]
  refine ⟨hodd,hL',hS',?_,?_,?_⟩
  · rw [hA]; exact ⟨3*t*y, by ring⟩
  · exact ⟨2, by simp only [pow_zero]; omega⟩
  · change (d:ℤ)*((rowColumnMoment σ:ℤ)+1) - (s:ℤ)*firstRowSum σ.transpose = _
    rw [hA,hB]
    have hyZ : (y:ℤ)+1 = 4*(t:ℤ) := by exact_mod_cast hyt
    have hdZ : (d:ℤ)+1 = 6*(t:ℤ) := by exact_mod_cast hd
    have hn : 1 ≤ 24*t^2 := Nat.succ_le_of_lt (by positivity)
    rw [Nat.cast_sub hn]
    change (d:ℤ)*(((12*t*y:ℕ):ℤ)+1) - ((3*y:ℕ):ℤ)*((6*t*y:ℕ):ℤ) = _
    push_cast
    have hy' : (y:ℤ) = 4*(t:ℤ)-1 := by omega
    have hd' : (d:ℤ) = 6*(t:ℤ)-1 := by omega
    rw [hy',hd']
    ring

open Filter in
/-- The reduced covariance of a width-three hook is a dyadic unit, and
convergence to it alone forces divergence of the counting fibers. -/
theorem tendsto_fiber_along_dyadic_hook_covariance {ι : Type*} {l : Filter ι} {f : ι → ℕ}
    {t : ℕ} (ht : 0 < t) (hf : Tendsto f l atTop)
    (h : ∀ e : ℕ, ∀ᶠ i in l, ((6*t-1:ℕ):ℤ)*(f i:ℤ) ≡
      ((24*t^2-1:ℕ):ℤ) [ZMOD ((2^e:ℕ):ℤ)]) :
    Tendsto (fun i => Set.ncard {ν : YoungDiagram | subdiagramCount ν = f i}) l atTop := by
  obtain ⟨hcop,hL,hS,hA,hphase,hZ⟩ := dyadicHook_primary_data ht
  apply tendsto_fiber_along_primary_power_covariance (dyadicHook t) (by decide : 1 < (2:ℕ))
    hcop hL hS hA hphase hf
  simpa only [hZ] using h

/-- Every odd dyadic class contains a subclass with arbitrarily many exact
count witnesses, all obtained from tails with power-of-two periods. -/
theorem exists_dyadic_hook_subclass_with_many_exact_counts (e r K : ℕ) (hr : Odd r) :
    ∃ E ≥ e, ∃ z N : ℕ, z ≡ r [MOD 2^e] ∧
      ∃ t > 0, ∃ T : Finset YoungDiagram, T.card = K ∧
        (∀ μ ∈ T, μ ∈ powerPeriodFirstRowTails (dyadicHook t) YoungDiagram.transpose 2 1 ∧
          ∃ j ≤ E, subdiagramCount μ = 2^j) ∧
        ∀ n ≥ N, n ≡ z [MOD 2^E] →
          (∀ μ ∈ T, tailMatches μ n) ∧
          2*K ≤ Set.ncard {ν : YoungDiagram | subdiagramCount ν = n} := by
  obtain ⟨t,ht,htr⟩ := exists_dyadic_hook_parameter e r hr
  let σ := dyadicHook t
  let d := 6*t-1
  let s := 3*(4*t-1)
  let m := 24*t^2-1
  obtain ⟨hcop,hL,hS,hA,hphase,hZ⟩ := dyadicHook_primary_data ht
  let D := powerPeriodFirstRowTails σ YoungDiagram.transpose 2 1
  have hD : D.Infinite := powerPeriodFirstRowTails_infinite_of_phase σ YoungDiagram.transpose
    (by decide) hcop hL hS subdiagramCount_transpose hphase
  obtain ⟨T,hT,hcard⟩ := hD.exists_subset_card_eq K
  let E := max e (T.sup subdiagramCount)
  have heE : e ≤ E := le_max_left _ _
  have hpow (μ : YoungDiagram) (hμ : μ ∈ T) : ∃ j ≤ E, subdiagramCount μ = 2^j := by
    obtain ⟨_,_,_,k,hk⟩ := hT hμ
    have hq : subdiagramCount μ = 2^(1+k) := by rw [pow_add]; exact hk
    refine ⟨1+k,?_ ,hq⟩
    have hqE : subdiagramCount μ ≤ E := (Finset.le_sup (f := subdiagramCount) hμ).trans (le_max_right _ _)
    exact (Nat.lt_pow_self (by decide : 1 < (2:ℕ)) : 1+k < 2^(1+k)).le.trans (hq ▸ hqE)
  obtain ⟨z,hz⟩ := exists_linear_modEq 0 d m (2^E) (pow_pos (by decide) _) (hcop.pow_left E).symm
  have hz' : d*z ≡ m [MOD 2^E] := by simpa only [zero_add,mul_comm z] using hz
  have hrz : z ≡ r [MOD 2^e] := by
    apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left e)
    exact (hz'.of_dvd (Nat.pow_dvd_pow 2 heE)).trans htr
  refine ⟨E,heE,z,T.sup tailBase,hrz,t,ht,T,hcard,fun μ hμ => ⟨hT hμ,hpow μ hμ⟩,?_⟩
  intro n hn hnz
  have hmatch (μ : YoungDiagram) (hμ : μ ∈ T) : tailMatches μ n := by
    obtain ⟨j,hj,hq⟩ := hpow μ hμ
    have hres := tailBase_primary_power_covariance_modEq σ hL hS hA (hT hμ)
    change (d:ℤ)*tailBase μ ≡ _ [ZMOD (subdiagramCount μ:ℤ)] at hres
    rw [hZ] at hres
    apply tailMatches_of_scaled_modEq (hq.symm ▸ hcop.pow_left j) hres
    rw [← Int.natCast_mul,Int.natCast_modEq_iff,hq]
    exact (((hnz.mul_left d).trans hz').of_dvd (Nat.pow_dvd_pow 2 hj))
  refine ⟨hmatch,?_⟩
  have hbound := twice_ncard_matching_tails_le T hn
  have heq : {μ | μ ∈ T ∧ tailMatches μ n} = (T : Set YoungDiagram) := by
    ext μ
    exact ⟨And.left, fun hm => ⟨hm,hmatch μ hm⟩⟩
  rwa [heq,Set.ncard_coe_finset,hcard] at hbound

end DyadicHookPeriods

section HookPrimePowerObstruction

private theorem prime_pow_le_of_dvd_consecutive_mul {p j x : ℕ}
    (hp : p.Prime) (hx : 0 < x) (hd : p^j ∣ x*(x+1)) : p^j ≤ x+1 := by
  by_cases hpx : p ∣ x
  · have hp1 : ¬ p ∣ x+1 := by
      intro h
      exact hp.not_dvd_one (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h hpx)
    have hm := (hp.coprime_iff_not_dvd.mpr hp1).pow_left j
    exact (Nat.le_of_dvd hx (hm.dvd_of_dvd_mul_right hd)).trans (Nat.le_succ _)
  · exact Nat.le_of_dvd (Nat.succ_pos _) (((hp.coprime_iff_not_dvd.mpr hpx).pow_left j).dvd_of_dvd_mul_left hd)

private theorem prime_pow_le_of_dvd_two_consecutive_products {p j x y : ℕ}
    (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hd : p^j ∣ (x*(x+1))*(y*(y+1))) :
    p^j ≤ (x+1)*(y+1) := by
  obtain ⟨a,b,ha,hb,hab⟩ := dvd_mul.mp hd
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (hab.symm ▸ dvd_mul_right a b)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (hab.symm ▸ dvd_mul_left b a)
  rw [hab]
  exact Nat.mul_le_mul (hi ▸ prime_pow_le_of_dvd_consecutive_mul hp hx (hi ▸ ha))
    (hk ▸ prime_pow_le_of_dvd_consecutive_mul hp hy (hk ▸ hb))

private theorem rowColumnCovarianceNumerator_hook (w h : ℕ) (hw : 1 ≤ w) :
    rowColumnCovarianceNumerator (hookDiagram w h hw) =
      (subdiagramCount (hookDiagram w h hw):ℤ) + rowColumnMoment (hookDiagram w h hw) := by
  let σ := hookDiagram w h hw
  let L := subdiagramCount σ
  let S := firstRowSum σ
  let A := firstRowSum σ.transpose
  let B := rowColumnMoment σ
  let y := h+1
  obtain ⟨hL,hS⟩ := hookDiagram_moments w h hw
  change L = 1+w*y at hL
  change 2*S = y*w*(w+1) at hS
  have hA : 2*A = w*y*(y+1) := by
    dsimp only [A, σ]
    rw [hookDiagram_transpose]
    have ha := (hookDiagram_moments (h+1) (w-1) (by omega)).2
    rw [Nat.sub_add_cancel hw] at ha
    exact ha
  have hB : 4*B = w*(w+1)*y*(y+1) := rowColumnMoment_hook w h hw
  have hprod : S*A = w*y*B := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4*(S*A) = (2*S)*(2*A) := by ring
      _ = (w*y)*(4*B) := by rw [hS,hA,hB]; ring
      _ = _ := by ring
  have hprod' : (S:ℤ)*A = (w:ℤ)*y*B := by exact_mod_cast hprod
  have hL' : (L:ℤ) = 1+(w:ℤ)*y := by exact_mod_cast hL
  change (L:ℤ)*((B:ℤ)+1)-(S:ℤ)*A = _
  rw [hL',hprod']
  ring

/-- If a transposed first-row extension of a hook has a prime-power period and
matches one, its first two untransposed rows have width two and the prime is three. -/
private theorem width_eq_two_and_prime_eq_three_of_hook_extension_matches_one
    {w h W p j : ℕ} (hw : 1 ≤ w) (hW : (hookDiagram w h hw).rowLen 0 ≤ W)
    (hp : p.Prime)
    (hq : subdiagramCount (prependRow W (hookDiagram w h hw) hW).transpose = p^j)
    (hm : tailMatches (prependRow W (hookDiagram w h hw) hW).transpose 1) :
    w = 2 ∧ W = 2 ∧ p = 3 := by
  let σ := hookDiagram w h hw
  let μ := (prependRow W σ hW).transpose
  let q := subdiagramCount μ
  have hqpow : q = p^j := hq
  let L := subdiagramCount σ
  let S := firstRowSum σ
  let B := rowColumnMoment σ
  let y := h+1
  have hy : 0 < y := Nat.succ_pos h
  have hww : w ≤ W := by simpa only [hookDiagram,rowLen_prependRow] using hW
  obtain ⟨hL,hS⟩ := hookDiagram_moments w h hw
  change L = 1+w*y at hL
  change 2*S = y*w*(w+1) at hS
  have hB : 4*B = w*(w+1)*y*(y+1) := rowColumnMoment_hook w h hw
  have hcov : rowColumnCovarianceNumerator σ = (L:ℤ)+(B:ℤ) :=
    rowColumnCovarianceNumerator_hook w h hw
  have hdelta := tailBase_transpose_prependRow_scaled_modEq σ hW
  change (L:ℤ)*tailBase μ ≡ rowColumnCovarianceNumerator σ [ZMOD (q:ℤ)] at hdelta
  rw [hcov] at hdelta
  have hone : (L:ℤ)*(tailBase μ:ℤ) ≡ (L:ℤ) [ZMOD (q:ℤ)] := by
    simpa only [Int.natCast_one,mul_one] using
      (Int.natCast_modEq_iff.mpr (show tailBase μ ≡ 1 [MOD q] from hm)).mul_left (L:ℤ)
  have hmod : (L:ℤ) ≡ (L:ℤ)+(B:ℤ) [ZMOD (q:ℤ)] := hone.symm.trans hdelta
  have hdB : q ∣ B := Int.natCast_dvd_natCast.mp (by
    simpa only [add_sub_cancel_left] using Int.modEq_iff_dvd.mp hmod)
  have hlinear : q+S = (W+1)*L := by
    dsimp only [q,μ]
    rw [subdiagramCount_transpose]
    exact subdiagramCount_prependRow_add_firstRowSum σ hW
  have hscaled : 2*q+(w+1)*(w*y) = 2*((W+1)*L) := by
    calc
      _ = 2*q+2*S := by rw [hS]; ring
      _ = 2*(q+S) := by ring
      _ = _ := by rw [hlinear]
  have hmin : (w+1)*(w*y+2) ≤ 2*q := by
    have hle := Nat.mul_le_mul_right (2*L) (Nat.succ_le_succ hww)
    rw [hL] at hle hscaled
    nlinarith only [hle,hscaled]
  have hw2 : 2 ≤ w := by
    by_contra! h
    have he : w = 1 := by omega
    have hbound : y+2 ≤ q := by
      rw [he, one_mul] at hmin
      change 2*(y+2) ≤ 2*q at hmin
      omega
    have hB' : 2*B = y*(y+1) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [← mul_assoc]
      change 4*B = 2*(y*(y+1))
      rw [hB, he, one_mul]
      ring
    have hdiv : p^j ∣ y*(y+1) := hqpow ▸ hB' ▸ dvd_mul_of_dvd_right hdB 2
    exact (not_le_of_gt (show y+1 < p^j by rw [← hqpow]; omega))
      (prime_pow_le_of_dvd_consecutive_mul hp hy hdiv)
  have hdiv : p^j ∣ (w*(w+1))*(y*(y+1)) := by
    have h0 : q ∣ 4*B := dvd_mul_of_dvd_right hdB 4
    rw [hB, mul_assoc (w*(w+1)) y (y+1), hqpow] at h0
    exact h0
  have hupper : q ≤ (w+1)*(y+1) := hqpow.symm ▸ prime_pow_le_of_dvd_two_consecutive_products hp hw hy hdiv
  have hw' : w = 2 := by
    have he : (w+1)*(w*y+2) ≤ (w+1)*(2*(y+1)) := by
      exact hmin.trans (by simpa only [mul_left_comm 2] using Nat.mul_le_mul_left 2 hupper)
    have he' := Nat.le_of_mul_le_mul_left he (Nat.succ_pos w)
    have hle : w*y ≤ 2*y := by omega
    exact le_antisymm (Nat.le_of_mul_le_mul_right hle hy) hw2
  have hq' : q = 3*(y+1) := by simp only [hw'] at hmin hupper; omega
  have hW' : W = 2 := by
    have hL' : L = 1+2*y := by rw [hL,hw']
    have hscale' : 2*(3*L) = 2*((W+1)*L) := by
      rw [← hscaled,hq',hw',hL']
      ring
    have he := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hscale'
    have hLpos : 0 < L := by rw [hL']; positivity
    have hW3 := Nat.eq_of_mul_eq_mul_right hLpos he
    omega
  have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (hqpow ▸ hq'.symm ▸ dvd_mul_right 3 (y+1))
  exact ⟨hw',hW',(Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3 |>.symm⟩

/-- In the width-two case the necessary shape and prime also suffice. -/
private theorem tailMatches_one_of_width_two_hook_extension_at_ternary_power {h j : ℕ}
    (hW : (hookDiagram 2 h (by decide)).rowLen 0 ≤ 2)
    (hq : subdiagramCount (prependRow 2 (hookDiagram 2 h (by decide)) hW).transpose = 3^j) :
    tailMatches (prependRow 2 (hookDiagram 2 h (by decide)) hW).transpose 1 := by
  let σ := hookDiagram 2 h (by decide)
  let μ := (prependRow 2 σ hW).transpose
  let q := subdiagramCount μ
  let L := subdiagramCount σ
  let B := rowColumnMoment σ
  let y := h+1
  have hy : 0 < y := Nat.succ_pos h
  have hqpow : q = 3^j := hq
  obtain ⟨hL,hS⟩ := hookDiagram_moments 2 h (by decide)
  change L = 1+2*y at hL
  change 2*firstRowSum σ = y*2*3 at hS
  have hqexact : q = 3*(y+1) := by
    have hc : q+firstRowSum σ = 3*L := by
      dsimp only [q,μ]
      rw [subdiagramCount_transpose]
      exact subdiagramCount_prependRow_add_firstRowSum σ hW
    omega
  have hy3 : 3 ∣ y+1 := by
    have hd : y+1 ∣ 3^j := hqpow ▸ hqexact.symm ▸ dvd_mul_left (y+1) 3
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
    have hkpos : k ≠ 0 := by rintro rfl; simp only [pow_zero] at hk; omega
    rw [hk]
    exact dvd_pow_self _ hkpos
  have hLC : (3:ℕ).Coprime L := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    have hd' : 3 ∣ 2*(y+1) := dvd_mul_of_dvd_right hy3 2
    have he : 2*(y+1) - L = 1 := by rw [hL]; omega
    exact Nat.prime_three.not_dvd_one (he ▸ Nat.dvd_sub hd' hd)
  have hB : 4*B = q*(2*y) := by
    rw [hqexact]
    have he : 4*B = 2*(2+1)*y*(y+1) := rowColumnMoment_hook 2 h (by decide)
    rw [he]
    ring
  have hdB : q ∣ B := by
    rw [hqpow]
    apply ((by decide : (3:ℕ).Coprime 4).pow_left j).dvd_of_dvd_mul_left
    exact hqpow ▸ hB.symm ▸ dvd_mul_right q (2*y)
  have hdelta := tailBase_transpose_prependRow_scaled_modEq σ hW
  change (L:ℤ)*tailBase μ ≡ rowColumnCovarianceNumerator σ [ZMOD (q:ℤ)] at hdelta
  rw [rowColumnCovarianceNumerator_hook] at hdelta
  have hcast : (q:ℤ) ∣ (B:ℤ) := Int.natCast_dvd_natCast.mpr hdB
  have hmod : (L:ℤ)+(B:ℤ) ≡ (L:ℤ) [ZMOD (q:ℤ)] := by
    simpa only [add_zero] using (Int.modEq_zero_iff_dvd.mpr hcast).add_left (L:ℤ)
  have hcov : (L:ℤ)*tailBase μ ≡ (L:ℤ)+(B:ℤ) [ZMOD (q:ℤ)] := hdelta
  have hcop : q.Coprime L := hqpow.symm ▸ hLC.pow_left j
  exact tailMatches_of_scaled_modEq hcop (hcov.trans hmod) (by simp)

/-- Matching one at a prime-power period characterizes the width-two ternary
extensions among all transposed first-row extensions of nonempty hooks. -/
theorem hook_extension_prime_power_matches_one_iff
    {w h W p j : ℕ} (hw : 1 ≤ w) (hW : (hookDiagram w h hw).rowLen 0 ≤ W)
    (hp : p.Prime)
    (hq : subdiagramCount (prependRow W (hookDiagram w h hw) hW).transpose = p^j) :
    tailMatches (prependRow W (hookDiagram w h hw) hW).transpose 1 ↔
      w = 2 ∧ W = 2 ∧ p = 3 := by
  refine ⟨width_eq_two_and_prime_eq_three_of_hook_extension_matches_one hw hW hp hq,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact tailMatches_one_of_width_two_hook_extension_at_ternary_power hW hq

end HookPrimePowerObstruction

/-- Power-of-two extensions of the dyadic hook never match the residue of one. -/
theorem not_tailMatches_one_of_dyadic_hook {t : ℕ} (_ht : 0 < t) {μ : YoungDiagram}
    (hμ : μ ∈ powerPeriodFirstRowTails (dyadicHook t) YoungDiagram.transpose 2 1) :
    ¬ tailMatches μ 1 := by
  obtain ⟨w,hw,rfl,e,hq⟩ := hμ
  have he : subdiagramCount (prependRow w (dyadicHook t) hw).transpose = 2^(1+e) := by
    rw [pow_add]
    exact hq
  intro hm
  have hc := (hook_extension_prime_power_matches_one_iff (w := 3) (h := 4*t-2)
    (by decide) hw Nat.prime_two he).mp hm
  omega


section UnboundedRankPrimePowerPeriods

private theorem exists_large_square_width_with_prime_dvd_binomial {p : ℕ}
    (hp : p.Prime) (r : ℕ) : ∃ N > r+1, p ∣ (2*N-1).choose N := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases htwo : p = 2
  · subst p
    let N := 4*r+3
    have h₁ := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2*N-1) (k := N) (p := 2)
    have h₂ := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := (2*N-1)/2) (k := N/2) (p := 2)
    have ha : (2*N-1)%2 = 1 := by dsimp only [N]; omega
    have hb : N%2 = 1 := by dsimp only [N]; omega
    have hc : ((2*N-1)/2)%2 = 0 := by dsimp only [N]; omega
    have hd : (N/2)%2 = 1 := by dsimp only [N]; omega
    rw [ha,hb,Nat.choose_self,one_mul] at h₁
    rw [hc,hd,Nat.choose_eq_zero_of_lt (by decide : 0 < 1),zero_mul] at h₂
    exact ⟨N,by dsimp only [N]; omega,Nat.modEq_zero_iff_dvd.mp (h₁.trans h₂)⟩
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    let N := (r+1)*p+(p-1)
    have hN : r+1 < N := by
      have he : r+1 ≤ (r+1)*p := Nat.le_mul_of_pos_right _ hp.pos
      dsimp only [N]
      omega
    have ha : (2*N-1)%p = p-3 := by
      have he : 2*N-1 = (2*(r+1)+1)*p+(p-3) := by
        calc
          _ = 2*((r+1)*p)+p+(p-3) := by dsimp only [N]; rw [Nat.mul_add]; omega
          _ = _ := by ring
      rw [he,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : p-3 < p)]
    have hb : N%p = p-1 := by
      dsimp only [N]
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : p-1 < p)]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2*N-1) (k := N) (p := p)
    rw [ha,hb,Nat.choose_eq_zero_of_lt (by omega : p-3 < p-1),zero_mul] at h
    exact ⟨N,hN,Nat.modEq_zero_iff_dvd.mp h⟩

private theorem clippedRectangle_count_of_scaled_dimensions {w h d z k : ℕ}
    (hw : 0 < w) (hk : 0 < k) (hW : w+1 = d*k) (hH : h+1 = z*k) :
    d*subdiagramCount (clippedRectangle w h) =
      (d+z)*subdiagramCount (dropFirstCol (clippedRectangle w h))+z := by
  have hcol : dropFirstCol (clippedRectangle w h) = clippedRectangle (w-1) h := by
    conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hw]
    exact dropFirstCol_clippedRectangle _ _
  let L := subdiagramCount (clippedRectangle w h)
  let U := subdiagramCount (clippedRectangle (w-1) h)
  have hL := clippedRectangle_count_add_one w h
  have hU := clippedRectangle_count_add_one (w-1) h
  rw [rectangle_count] at hL hU
  rw [Nat.sub_add_cancel hw] at hU
  have hbin := rectangle_count_choose_succ_width w (h+1)
  rw [← hL,← hU,show w+(h+1)+1 = (d+z)*k by rw [add_comm w,add_assoc, hW,hH]; ring,hW] at hbin
  change (d*k)*(L+1) = ((d+z)*k)*(U+1) at hbin
  have he : (d*(L+1))*k = ((d+z)*(U+1))*k := by
    calc
      _ = (d*k)*(L+1) := by ring
      _ = ((d+z)*k)*(U+1) := hbin
      _ = _ := by ring
  have hf := Nat.eq_of_mul_eq_mul_right hk he
  rw [hcol]
  change d*L = (d+z)*U+z
  rw [Nat.mul_add,Nat.mul_add,mul_one,mul_one] at hf
  omega

private theorem coprime_col_of_scaled_count {d z L U : ℕ} (hcop : d.Coprime z)
    (he : d*L = (d+z)*U+z) : d.Coprime U := by
  let g := d.gcd U
  have hgD : g ∣ d := Nat.gcd_dvd_left _ _
  have hgU : g ∣ U := Nat.gcd_dvd_right _ _
  have hgZ : g ∣ z := by
    have hg := Nat.dvd_sub (dvd_mul_of_dvd_left hgD L) (dvd_mul_of_dvd_right hgU (d+z))
    rwa [he,Nat.add_sub_cancel_left] at hg
  have h1 : g ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hgD hgZ
  exact (Nat.dvd_one.mp h1 : g = 1)

private theorem clippedSquare_count_eq_twice_col_count_add_one {w : ℕ} (hw : 0 < w) :
    subdiagramCount (clippedRectangle w w) =
      2*subdiagramCount (dropFirstCol (clippedRectangle w w))+1 := by
  simpa using clippedRectangle_count_of_scaled_dimensions (d := 1) (z := 1) (k := w+1)
    hw (Nat.succ_pos w) (by simp) (by simp)

private theorem durfeeRank_extendCol_clippedSquare {w b : ℕ} (hw : 0 < w) :
    durfeeRank (extendCol (clippedRectangle w w) b) = w := by
  apply le_antisymm
  · by_contra! h
    have he := (mem_diag_iff_lt_durfeeRank _ w).mpr h
    rcases mem_extendCol.mp he with hm | hz
    · exact (mem_clippedRectangle.mp hm).1 rfl
    · exact hw.ne' hz.1
  · have he : (w-1,w-1) ∈ extendCol (clippedRectangle w w) b := by
      apply mem_extendCol.mpr
      exact Or.inl (mem_clippedRectangle.mpr ⟨by intro he; have := congrArg Prod.fst he; omega,
        by omega,by omega⟩)
    have hn := (mem_diag_iff_lt_durfeeRank _ (w-1)).mp he
    omega

/-- For each prime, clipped squares with a lengthened first column yield
arbitrarily high Durfee ranks at arbitrarily large powers of that prime.
At each chosen rank, all sufficiently large exponents in one arithmetic
progression are attained. -/
theorem exists_rank_with_col_extensions_at_prime_powers {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ w > r, ∃ d > 0, ∃ E : ℕ, ∀ j ≥ E, ∃ b : ℕ,
      subdiagramCount (extendCol (clippedRectangle w w) b) = p^(d*j) ∧
      durfeeRank (extendCol (clippedRectangle w w) b) = w := by
  obtain ⟨N,hN,hbin⟩ := exists_large_square_width_with_prime_dvd_binomial hp r
  let w := N-1
  have hw : 0 < w := by dsimp only [w]; omega
  have hwN : w+1=N := by dsimp only [w]; omega
  let μ := clippedRectangle w w
  let U := subdiagramCount (dropFirstCol μ)
  have hU : 0 < U := count_pos _
  have hUeq : U+1 = (2*N-1).choose N := by
    have hcol : dropFirstCol μ = clippedRectangle (w-1) w := by
      change dropFirstCol (clippedRectangle w w) = _
      conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hw]
      exact dropFirstCol_clippedRectangle _ _
    dsimp only [U]
    rw [hcol,clippedRectangle_count_add_one,rectangle_count,Nat.sub_add_cancel hw,hwN,
      show w+N = 2*N-1 by omega]
  have hcop : p.Coprime U := by
    apply hp.coprime_iff_not_dvd.mpr
    intro he
    have hf := Nat.dvd_sub (hUeq ▸ hbin) he
    rw [show U+1-U=1 by omega] at hf
    exact hp.not_dvd_one hf
  let d := U.totient
  have hd : 0 < d := Nat.totient_pos.mpr hU
  refine ⟨w,by dsimp only [w]; omega,d,hd,2*U+1,?_⟩
  intro j hj
  have hE : 2*U+1 ≤ d*j := hj.trans (Nat.le_mul_of_pos_left _ hd)
  have hlarge : 2*U+1 ≤ p^(d*j) := hE.trans (Nat.lt_pow_self hp.one_lt).le
  have hq : p^(d*j) ≡ 1 [MOD U] := by
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hcop).pow j
  have hbase : 2*U+1 ≡ 1 [MOD U] := by
    simpa only [add_comm] using modEq_add_mul_right 1 2 U
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hlarge).mp (hbase.trans hq.symm)
  refine ⟨b,?_,durfeeRank_extendCol_clippedSquare hw⟩
  rw [subdiagramCount_extendCol,clippedSquare_count_eq_twice_col_count_add_one hw]
  change 2*U+1+b*U = p^(d*j)
  rw [mul_comm b U]
  omega


open Filter in
/-- Along the factorial powers of every prime, each fixed lower bound on
Durfee rank still leaves a counting fiber that diverges. The witnesses can
be taken at pairwise distinct Durfee ranks. -/
theorem tendsto_high_rank_fiber_at_factorial_prime_powers {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    Tendsto (fun n : ℕ => Set.ncard {μ : YoungDiagram | r ≤ durfeeRank μ ∧
      subdiagramCount μ = p^(n.factorial)}) atTop atTop := by
  classical
  let good : Set ℕ := {w | r ≤ w ∧ ∃ d > 0, ∃ E : ℕ, ∀ j ≥ E, ∃ b : ℕ,
    subdiagramCount (extendCol (clippedRectangle w w) b) = p^(d*j) ∧
    durfeeRank (extendCol (clippedRectangle w w) b) = w}
  have hinf : good.Infinite := by
    intro hf
    obtain ⟨B,hB⟩ := hf.bddAbove
    obtain ⟨w,hw,hd⟩ := exists_rank_with_col_extensions_at_prime_powers hp (max r B)
    have hw' : w ∈ good := ⟨(le_max_left _ _).trans hw.le,hd⟩
    exact (not_lt_of_ge (hB hw')) ((le_max_right _ _).trans_lt hw)
  apply tendsto_atTop_atTop.mpr
  intro K
  obtain ⟨W,hW,hcard⟩ := hinf.exists_subset_card_eq K
  have hex (w : (W : Set ℕ)) : ∃ d > 0, ∃ E : ℕ, ∀ j ≥ E, ∃ b : ℕ,
      subdiagramCount (extendCol (clippedRectangle w.val w.val) b) = p^(d*j) ∧
      durfeeRank (extendCol (clippedRectangle w.val w.val) b) = w.val := (hW w.property).2
  choose d hd E hE using hex
  let bound := Finset.univ.sup (fun w : (W : Set ℕ) => max (d w) (E w * d w))
  refine ⟨bound,fun n hn => ?_⟩
  have build (w : (W : Set ℕ)) : ∃ b : ℕ,
      subdiagramCount (extendCol (clippedRectangle w.val w.val) b) = p^n.factorial ∧
      durfeeRank (extendCol (clippedRectangle w.val w.val) b) = w.val := by
    have hb : max (d w) (E w * d w) ≤ n :=
      (Finset.le_sup (f := fun w : (W : Set ℕ) => max (d w) (E w*d w)) (Finset.mem_univ w)).trans hn
    have hdiv : d w ∣ n.factorial := Nat.dvd_factorial (hd w) ((le_max_left _ _).trans hb)
    have hq : E w ≤ n.factorial / d w := (Nat.le_div_iff_mul_le (hd w)).mpr
      (((le_max_right _ _).trans hb).trans (Nat.self_le_factorial _))
    obtain ⟨b,hb,hr⟩ := hE w (n.factorial / d w) hq
    rw [mul_comm (d w), Nat.div_mul_cancel hdiv] at hb
    exact ⟨b,hb,hr⟩
  choose b hb using build
  let F : Set YoungDiagram := {μ | r ≤ durfeeRank μ ∧ subdiagramCount μ = p^n.factorial}
  let : Finite F := ((subdiagramCount_fiber_finite _).subset fun _ hμ => hμ.2).to_subtype
  let f (w : (W : Set ℕ)) : F := ⟨extendCol (clippedRectangle w.val w.val) (b w),
    ((hb w).2.symm ▸ (hW w.property).1), (hb w).1⟩
  have hf : Function.Injective f := by
    intro u v huv
    have hh := congrArg (fun μ : F => durfeeRank μ.val) huv
    change durfeeRank (extendCol (clippedRectangle u.val u.val) (b u)) =
      durfeeRank (extendCol (clippedRectangle v.val v.val) (b v)) at hh
    rw [(hb u).2,(hb v).2] at hh
    exact Subtype.ext hh
  change K ≤ F.ncard
  simpa only [Nat.card_coe_set_eq,Set.ncard_coe_finset,hcard] using Nat.card_le_card_of_injective f hf

open Filter in
/-- Agreement with a reduced positive rational modulo every modulus coprime
to its denominator forces divergence of the fiber above any fixed Durfee rank. -/
theorem tendsto_high_rank_fiber_along_positive_rational {ι : Type*} {l : Filter ι}
    {f : ι → ℕ} {d z : ℕ} (hd : 0 < d) (hz : 0 < z) (hcop : d.Coprime z) (r : ℕ)
    (hf : Tendsto f l atTop)
    (hmod : ∀ q : ℕ, 0 < q → q.Coprime d → ∀ᶠ i in l, d*f i ≡ z [MOD q]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | r ≤ durfeeRank μ ∧
      subdiagramCount μ = f i}) l atTop := by
  classical
  apply tendsto_atTop.mpr
  intro K
  let c (j : Fin K) := r+j.val+2
  let w (j : Fin K) := d*c j-1
  let h (j : Fin K) := z*c j-1
  let σ (j : Fin K) := clippedRectangle (w j) (h j)
  let U (j : Fin K) := subdiagramCount (dropFirstCol (σ j))
  have hc (j : Fin K) : 0 < c j := by dsimp only [c]; omega
  have hwC (j : Fin K) : c j-1 ≤ w j := by
    exact Nat.sub_le_sub_right (Nat.le_mul_of_pos_left _ hd) _
  have hhC (j : Fin K) : c j-1 ≤ h j := by
    exact Nat.sub_le_sub_right (Nat.le_mul_of_pos_left _ hz) _
  have hw (j : Fin K) : 0 < w j := by have := hwC j; dsimp only [c] at this; omega
  have hh (j : Fin K) : 0 < h j := by have := hhC j; dsimp only [c] at this; omega
  have hW (j : Fin K) : w j+1 = d*c j := Nat.sub_add_cancel (Nat.mul_pos hd (hc j))
  have hH (j : Fin K) : h j+1 = z*c j := Nat.sub_add_cancel (Nat.mul_pos hz (hc j))
  have hσ (j : Fin K) : d*subdiagramCount (σ j) = (d+z)*U j+z :=
    clippedRectangle_count_of_scaled_dimensions (hw j) (hc j) (hW j) (hH j)
  have hbase (j : Fin K) : d*subdiagramCount (σ j) ≡ z [MOD U j] := by
    rw [hσ,add_comm]
    exact modEq_add_mul_right z (d+z) (U j)
  have hbuild (j : Fin K) : ∀ᶠ i in l, ∃ b : ℕ, subdiagramCount (extendCol (σ j) b) = f i := by
    have hUcop : (U j).Coprime d := (coprime_col_of_scaled_count hcop (hσ j)).symm
    filter_upwards [(tendsto_atTop.mp hf (subdiagramCount (σ j))),hmod (U j) (count_pos _) hUcop]
      with i hi hr
    have hres := Nat.ModEq.cancel_left_of_coprime hUcop ((hbase j).trans hr.symm)
    obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hi).mp hres
    refine ⟨b,?_⟩
    rw [subdiagramCount_extendCol]
    change subdiagramCount (σ j)+b*U j = f i
    rw [mul_comm b (U j)]
    omega
  filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset (Fin K))).mpr
    (fun j _ => hbuild j)] with i hi
  obtain ⟨b,hb⟩ := Classical.skolem.mp (fun j => hi j (Finset.mem_univ j))
  have hrank (j : Fin K) : r ≤ durfeeRank (extendCol (σ j) (b j)) := by
    have hrow : r+j.val < h j := by have := hhC j; dsimp only [c] at this; omega
    have hcol : r+j.val < w j := by have := hwC j; dsimp only [c] at this; omega
    have he : (r+j.val,r+j.val) ∈ extendCol (σ j) (b j) := by
      apply mem_extendCol.mpr
      apply Or.inl
      apply mem_clippedRectangle.mpr
      exact ⟨fun e => (ne_of_lt hcol) (congrArg Prod.snd e),hrow.trans (Nat.lt_succ_self _),
        hcol.trans (Nat.lt_succ_self _)⟩
    have hj := (mem_diag_iff_lt_durfeeRank _ (r+j.val)).mp he
    omega
  let F : Set YoungDiagram := {μ | r ≤ durfeeRank μ ∧ subdiagramCount μ = f i}
  let : Finite F := ((subdiagramCount_fiber_finite _).subset fun _ hμ => hμ.2).to_subtype
  let g (j : Fin K) : F := ⟨extendCol (σ j) (b j),hrank j,hb j⟩
  have hwidth (j : Fin K) : (g j).val.rowLen 0 = w j+1 := by
    apply eq_of_lt_iff_lt
    intro s
    rw [← YoungDiagram.mem_iff_lt_rowLen]
    change (0,s) ∈ extendCol (σ j) (b j) ↔ s < w j+1
    rw [mem_extendCol]
    constructor
    · rintro (hmem | ⟨rfl,_⟩)
      · exact (mem_clippedRectangle.mp hmem).2.2
      · exact Nat.succ_pos _
    · intro hs
      have hne : (0,s) ≠ (h j,w j) := fun he => (hh j).ne (congrArg Prod.fst he)
      exact Or.inl (mem_clippedRectangle.mpr ⟨hne,Nat.zero_lt_succ _,hs⟩)
  have hg : Function.Injective g := by
    intro a b hab
    have hh := congrArg (fun μ : F => μ.val.rowLen 0) hab
    rw [hwidth a,hwidth b,hW,hW] at hh
    have he := Nat.eq_of_mul_eq_mul_left hd hh
    exact Fin.ext (by dsimp only [c] at he; omega)
  change K ≤ F.ncard
  simpa only [Nat.card_fin,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective g hg

open Filter in
/-- Inputs approaching a positive integer modulo every fixed modulus have
arbitrarily many witnesses of arbitrarily large Durfee rank. -/
theorem tendsto_high_rank_fiber_along_positive_integer {ι : Type*} {l : Filter ι}
    {f : ι → ℕ} {m : ℕ} (hm : 0 < m) (r : ℕ) (hf : Tendsto f l atTop)
    (hmod : ∀ d : ℕ, 0 < d → ∀ᶠ i in l, f i ≡ m [MOD d]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | r ≤ durfeeRank μ ∧
      subdiagramCount μ = f i}) l atTop := by
  apply tendsto_high_rank_fiber_along_positive_rational Nat.one_pos hm (Nat.coprime_one_left _) r hf
  intro q hq _
  simpa only [one_mul] using hmod q hq


/-- Every reduced congruence class contains arbitrarily large primes with
arbitrarily many exact diagrams above any prescribed Durfee rank. -/
theorem exists_prime_in_class_with_many_high_rank_diagrams {M a : ℕ} (hM : 0 < M)
    (ha : a.Coprime M) (r K B : ℕ) :
    ∃ n > B, n.Prime ∧ n ≡ a [MOD M] ∧
      K ≤ Set.ncard {μ : YoungDiagram | r ≤ durfeeRank μ ∧ subdiagramCount μ = n} := by
  classical
  obtain ⟨c,hc⟩ := exists_linear_modEq 0 a 1 M hM ha
  let d := c+M
  have hd : 0 < d := by dsimp only [d]; omega
  have hda : d*a ≡ 1 [MOD M] := by
    have he : d ≡ c [MOD M] := by simpa only [one_mul,d] using modEq_add_mul_right c 1 M
    exact (he.mul_right a).trans (by simpa only [zero_add] using hc)
  have hdM : d.Coprime M := Nat.coprime_of_mul_modEq_one a hda
  let S (i : ℕ) := (Finset.Icc 1 i).filter fun q => q.Coprime d
  let Q (i : ℕ) := M * ∏ q ∈ S i, q
  have hQ (i : ℕ) : 0 < Q i :=
    Nat.mul_pos hM (Finset.prod_pos fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
  have hdQ (i : ℕ) : d.Coprime (Q i) := Nat.coprime_mul_iff_right.mpr
    ⟨hdM,Nat.coprime_prod_right_iff.mpr fun q hq => (Finset.mem_filter.mp hq).2.symm⟩
  have hx (i : ℕ) : ∃ n > i, n.Prime ∧ n ≡ a [MOD M] ∧ d*n ≡ 1 [MOD Q i] := by
    obtain ⟨v,hv⟩ := exists_linear_modEq 0 d 1 (Q i) (hQ i) (hdQ i)
    have hv' : v*d ≡ 1 [MOD Q i] := by simpa only [zero_add] using hv
    have hvcop : v.Coprime (Q i) := Nat.coprime_of_mul_modEq_one d hv'
    obtain ⟨n,hn,hprime,hq⟩ := Nat.forall_exists_prime_gt_and_modEq i (hQ i).ne' hvcop
    have hn' : d*n ≡ 1 [MOD Q i] := by
      rw [mul_comm d n]
      exact (hq.mul_right d).trans hv'
    have ha' := Nat.ModEq.cancel_left_of_coprime hdM.symm
      ((hn'.of_dvd (dvd_mul_right M _)).trans hda.symm)
    exact ⟨n,hn,hprime,ha',hn'⟩
  choose f hf hprime hclass hmod using hx
  have hgo : Filter.Tendsto f Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun i => ⟨i,fun j hj => hj.trans (hf j).le⟩)
  have hR (q : ℕ) (hq : 0 < q) (hcop : q.Coprime d) :
      ∀ᶠ i in Filter.atTop, d*f i ≡ 1 [MOD q] := by
    filter_upwards [Filter.eventually_ge_atTop q] with i hi
    exact (hmod i).of_dvd (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq,hi⟩,hcop⟩)) M)
  have hT := tendsto_high_rank_fiber_along_positive_rational hd Nat.one_pos
    (Nat.coprime_one_right d) r hgo hR
  obtain ⟨i,hi⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hT K)
  let j := max i B
  exact ⟨f j,(le_max_right _ _).trans_lt (hf j),hprime j,hclass j,hi j (le_max_left _ _)⟩

/-- Arbitrarily large primes can have arbitrarily many witnesses above any
fixed Durfee-rank threshold. -/
theorem exists_prime_with_many_high_rank_diagrams (r K B : ℕ) :
    ∃ n > B, n.Prime ∧ K ≤ Set.ncard {μ : YoungDiagram | r ≤ durfeeRank μ ∧
      subdiagramCount μ = n} := by
  obtain ⟨n,hn,hprime,_,hF⟩ := exists_prime_in_class_with_many_high_rank_diagrams
    (M := 1) (a := 0) Nat.one_pos (Nat.coprime_one_right _) r K B
  exact ⟨n,hn,hprime,hF⟩

end UnboundedRankPrimePowerPeriods


section ClippedSquareSmoothObstruction

private def columnExtendedClippedSquares : Set YoungDiagram :=
  {μ | ∃ w > 0, ∃ b, μ = extendCol (clippedRectangle w w) b}

private theorem durfeeRank_sq_le_subdiagramCount_of_columnExtendedClippedSquare
    {μ : YoungDiagram} (hμ : μ ∈ columnExtendedClippedSquares) :
    durfeeRank μ ^ 2 ≤ subdiagramCount μ := by
  obtain ⟨w,hw,b,rfl⟩ := hμ
  rw [durfeeRank_extendCol_clippedSquare hw]
  let τ := hookDiagram w (w-1) hw
  have hτ : τ ≤ extendCol (clippedRectangle w w) b := by
    rintro ⟨i,j⟩ hmem
    apply mem_extendCol.mpr
    apply Or.inl
    apply mem_clippedRectangle.mpr
    change (i,j) ∈ prependRow w (oneColumn (w-1)) ((oneColumn_width_le _).trans hw) at hmem
    cases i with
    | zero =>
      have hj := mem_prependRow_zero.mp hmem
      exact ⟨by intro he; have := congrArg Prod.fst he; omega,by omega,by omega⟩
    | succ i =>
      obtain ⟨hi,rfl⟩ := mem_oneColumn_iff.mp (mem_prependRow_succ.mp hmem)
      exact ⟨by intro he; have := congrArg Prod.snd he; omega,by omega,by omega⟩
  have hc : subdiagramCount τ ≤ subdiagramCount (extendCol (clippedRectangle w w) b) :=
    Set.ncard_le_ncard (fun ν hν => (show ν ≤ τ from hν).trans hτ) (subdiagrams_finite _)
  have he := (hookDiagram_moments w (w-1) hw).1
  rw [Nat.sub_add_cancel hw] at he
  rw [pow_two]
  exact (Nat.le_add_left (w*w) 1).trans (he ▸ hc)

private theorem injOn_durfeeRank_columnExtendedClippedSquares (m : ℕ) :
    Set.InjOn durfeeRank {μ | μ ∈ columnExtendedClippedSquares ∧ subdiagramCount μ = m} := by
  rintro _ ⟨⟨w,hw,b,rfl⟩,ha⟩ _ ⟨⟨v,hv,c,rfl⟩,hb⟩ he
  rw [durfeeRank_extendCol_clippedSquare hw,durfeeRank_extendCol_clippedSquare hv] at he
  subst v
  rw [subdiagramCount_extendCol] at ha hb
  have hc := Nat.add_left_cancel (ha.trans hb.symm)
  have hU : 0 < subdiagramCount (dropFirstCol (clippedRectangle w w)) := count_pos _
  exact congrArg (extendCol (clippedRectangle w w)) (Nat.eq_of_mul_eq_mul_right hU hc)

private theorem clippedSquare_periodWeight_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      tailFamily_periodWeight columnExtendedClippedSquares m ≤ C * (m:ℝ)^(-1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := periodWeight_bound_of_width_encoding 1 4 (by norm_num)
    (fun m => {μ | μ ∈ columnExtendedClippedSquares ∧ subdiagramCount μ = m})
    (fun μ _ => durfeeRank μ)
    (fun m => (subdiagramCount_fiber_finite m).subset fun _ hμ => hμ.2)
    (fun m _ ha _ hb he => injOn_durfeeRank_columnExtendedClippedSquares m ha hb (congrFun he 0))
    (by
      intro m μ hμ
      simp only [Fin.prod_univ_one, Nat.reduceAdd, pow_one]
      have hpos : 1 ≤ durfeeRank μ := by
        obtain ⟨w,hw,b,rfl⟩ := hμ.1
        rw [durfeeRank_extendCol_clippedSquare hw]
        exact hw
      have hsq : durfeeRank μ^2 ≤ m := hμ.2 ▸
        durfeeRank_sq_le_subdiagramCount_of_columnExtendedClippedSquare hμ.1
      have hpos' : 1 ≤ (durfeeRank μ:ℝ) := by exact_mod_cast hpos
      have hsq' : (durfeeRank μ:ℝ)^2 ≤ m := by exact_mod_cast hsq
      have he : (durfeeRank μ:ℝ)+1 ≤ 2*(durfeeRank μ:ℝ) := by linarith only [hpos']
      calc
        _ ≤ (2*(durfeeRank μ:ℝ))^2 := pow_le_pow_left₀ (by positivity) he 2
        _ ≤ _ := by nlinarith only [hsq'])
  refine ⟨C,hC,?_⟩
  intro m hm
  simpa only [tailFamily_periodWeight,Nat.cast_one,show -(1/((1:ℝ)+1)^2) = -1/4 by norm_num] using h m hm

/-- Even with unbounded Durfee rank, the column-extended clipped squares
supported on finitely many primes have only finitely many matches on some
profile in every prescribed congruence class. -/
theorem exists_profile_finitely_many_columnExtended_clippedSquare_matches
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (d r : ℕ) (hd : 0 < d) :
    ∃ R : ResidueProfile, R.value d = r % d ∧
      {μ | (∃ w > 0, ∃ b, μ = extendCol (clippedRectangle w w) b) ∧
        (subdiagramCount μ).primeFactors ⊆ P ∧ profileMatches R μ}.Finite := by
  obtain ⟨C,_,hC⟩ := clippedSquare_periodWeight_le
  let T : Set YoungDiagram := {μ | μ ∈ columnExtendedClippedSquares ∧ (subdiagramCount μ).primeFactors ⊆ P}
  have hs := summable_smooth_restricted_family columnExtendedClippedSquares P hP C (-1/4) (by norm_num) hC
  obtain ⟨R,hR,hf⟩ := exists_profile_finitely_many_matches_of_summable_periods_with_residue T d r hd hs
  refine ⟨R,hR,?_⟩
  simpa only [T,columnExtendedClippedSquares,Set.mem_ofPred_eq,and_assoc] using hf

end ClippedSquareSmoothObstruction


private theorem hook_parameter_period_le_of_nonexceptional_rational
    (d : ℕ) (z : ℤ) (hd : 0 < d)
    (hhalf : ∀ b : ℕ, 0 < b → (d:ℤ)*((b:ℤ)+1) ≠ 2*z)
    (hfrac : ∀ t : ℕ, 0 < t → 2*z*(t:ℤ) ≠ (d:ℤ)*((t:ℤ)-1))
    {b t : ℕ} (hb : 0 < b) (ht : 0 < t)
    (he : (2*z) ≡ (d:ℤ)*((b:ℤ)+1) [ZMOD ((t*b+1:ℕ):ℤ)]) :
    t*b+1 ≤ d*(d+2*z.natAbs+1)+2*z.natAbs+1 := by
  let A := 2*z.natAbs
  let Q := t*b+1
  let C := d+A
  by_contra! hlarge
  change d*(C+1)+A+1 < Q at hlarge
  have hA : A < Q := by omega
  have hdC : d ≤ C := Nat.le_add_right _ _
  have hbQ : b+1 ≤ Q := Nat.succ_le_succ (Nat.le_mul_of_pos_left _ ht)
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  change (d:ℤ)*((b:ℤ)+1)-2*z = (Q:ℤ)*k at hk
  have hA' : -(A:ℤ) ≤ 2*z ∧ 2*z ≤ (A:ℤ) := by dsimp only [A]; omega
  have hbQ' : (b:ℤ)+1 ≤ (Q:ℤ) := by exact_mod_cast hbQ
  have hAQ' : (A:ℤ) < (Q:ℤ) := by exact_mod_cast hA
  have hQpos : 0 < (Q:ℤ) := by exact_mod_cast (show 0 < Q by omega)
  have hk0 : 0 ≤ k := by
    by_contra! hh
    have h1 := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hQpos.le
    have h2 : 0 ≤ (d:ℤ)*((b:ℤ)+1) := by positivity
    linarith only [h1,h2,hk,hA'.2,hAQ']
  have hkd : k ≤ (d:ℤ) := by
    by_contra! hh
    have h1 := mul_le_mul_of_nonneg_left (show (d:ℤ)+1 ≤ k by omega) hQpos.le
    have h2 := mul_le_mul_of_nonneg_left hbQ' (show 0 ≤ (d:ℤ) by positivity)
    nlinarith only [h1,h2,hk,hA'.1,hAQ']
  by_cases hbig : C < b
  · have heq : (b:ℤ)*((d:ℤ)-k*(t:ℤ)) = k+2*z-d := by
      have hs : (Q:ℤ) = (t:ℤ)*(b:ℤ)+1 := by exact_mod_cast (show Q=t*b+1 from rfl)
      rw [hs] at hk
      linear_combination hk
    have habs : (k+2*z-(d:ℤ)).natAbs ≤ C := by dsimp only [C]; omega
    have hdvd : b ∣ (k+2*z-(d:ℤ)).natAbs := by
      rw [← heq,Int.natAbs_mul,Int.natAbs_natCast]
      exact dvd_mul_right _ _
    have hzero : k+2*z-(d:ℤ) = 0 := by
      by_contra hne
      have hn : 0 < (k+2*z-(d:ℤ)).natAbs := Int.natAbs_pos.mpr hne
      exact (not_le_of_gt hbig) ((Nat.le_of_dvd hn hdvd).trans habs)
    have hkt : (d:ℤ)-k*(t:ℤ) = 0 := by
      rw [hzero] at heq
      exact (mul_eq_zero.mp heq).resolve_left (by exact_mod_cast hb.ne')
    apply hfrac t ht
    linear_combination (t:ℤ)*hzero + hkt
  · have hsmall : (d:ℤ)*((b:ℤ)+1) ≤ (d:ℤ)*((C:ℤ)+1) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ (le_of_not_gt hbig)) (by positivity)
    have hQ : (d:ℤ)*((C:ℤ)+1)+(A:ℤ)+1 < (Q:ℤ) := by exact_mod_cast hlarge
    have hkz : k = 0 := by
      by_contra hh
      have he := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hQpos.le
      linarith only [hsmall,hQ,he,hk,hA'.1]
    apply hhalf b hb
    rw [hkz,mul_zero] at hk
    exact sub_eq_zero.mp hk

private theorem hook_tailBase_double_modEq (b t : ℕ) (hb : 0 < b) (ht : 0 < t) :
    let μ := hookDiagram b (t-1) hb
    2*(tailBase μ:ℤ) ≡ (b:ℤ)+1 [ZMOD (subdiagramCount μ:ℤ)] := by
  dsimp only
  let μ := hookDiagram b (t-1) hb
  obtain ⟨hC,hS⟩ := hookDiagram_moments b (t-1) hb
  rw [Nat.sub_add_cancel ht] at hC hS
  have hC' : (subdiagramCount μ:ℤ) = 1+(b:ℤ)*t := by exact_mod_cast hC
  have hS' : 2*(firstRowSum μ:ℤ) = (t:ℤ)*b*(b+1) := by exact_mod_cast hS
  have hdiv : (subdiagramCount μ:ℤ) ∣ 2*(firstRowSum μ:ℤ) - -((b:ℤ)+1) := by
    exact ⟨(b:ℤ)+1, by rw [hC',hS']; ring⟩
  simpa only [neg_neg] using tailBase_scaled_modEq μ hdiv

/-- The rational residues attained by infinitely many full hook periods are
exactly the half-integers at least one and the values `(t-1)/(2*t)`. -/
theorem infinite_hook_tails_agree_scaled_iff (d : ℕ) (hd : 0 < d) (z : ℤ) :
    {μ | (∃ (b h : ℕ) (hb : 0 < b), μ = hookDiagram b h hb) ∧
      (d:ℤ)*tailBase μ ≡ z [ZMOD (subdiagramCount μ:ℤ)]}.Infinite ↔
      (∃ b : ℕ, 0 < b ∧ (d:ℤ)*(b+1) = 2*z) ∨
      (∃ t : ℕ, 0 < t ∧ 2*z*(t:ℤ) = (d:ℤ)*(t-1)) := by
  let T : Set YoungDiagram := {μ | (∃ (b h : ℕ) (hb : 0 < b), μ = hookDiagram b h hb) ∧
    (d:ℤ)*tailBase μ ≡ z [ZMOD (subdiagramCount μ:ℤ)]}
  constructor
  · intro hT
    by_contra! hexcluded
    let B := d*(d+2*z.natAbs+1)+2*z.natAbs+1
    obtain ⟨μ,hμ,hB⟩ := exists_large_count_of_infinite_tails hT B
    obtain ⟨⟨b,h,hb,rfl⟩,hcov⟩ := hμ
    let t := h+1
    have ht : 0 < t := Nat.succ_pos h
    have ht' : t-1 = h := Nat.add_sub_cancel h 1
    have hC : subdiagramCount (hookDiagram b h hb) = t*b+1 := by
      rw [(hookDiagram_moments b h hb).1,add_comm,mul_comm b]
    have hD := hook_tailBase_double_modEq b t hb ht
    rw [ht'] at hD
    dsimp only at hD
    rw [hC] at hD hcov
    have he : 2*z ≡ (d:ℤ)*(b+1) [ZMOD ((t*b+1:ℕ):ℤ)] := by
      have h₁ := hcov.mul_left 2
      have h₂ := hD.mul_left (d:ℤ)
      rw [mul_left_comm (d:ℤ) 2] at h₂
      exact h₁.symm.trans h₂
    rw [hC] at hB
    exact hB.not_ge (hook_parameter_period_le_of_nonexceptional_rational d z hd hexcluded.1 hexcluded.2 hb ht he)
  · intro h
    have hex (B : ℕ) : ∃ b t : ℕ, 0 < b ∧ 0 < t ∧ B < t*b+1 ∧ (t*b+1).Coprime 2 ∧
        (d:ℤ)*(b+1) ≡ 2*z [ZMOD ((t*b+1:ℕ):ℤ)] := by
      rcases h with ⟨b,hb,he⟩ | ⟨t,ht,he⟩
      · let t := 2*(B+1)
        have ht : 0 < t := by dsimp only [t]; omega
        have hle : t ≤ t*b := Nat.le_mul_of_pos_right _ hb
        refine ⟨b,t,hb,ht,by dsimp only [t] at *; omega,?_,he.symm ▸ Int.ModEq.refl _⟩
        apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
        obtain ⟨y,hy⟩ := show 2 ∣ t*b from dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        rw [hy]
        omega
      · let b := 2*(B+1)
        have hb : 0 < b := by dsimp only [b]; omega
        have hle : b ≤ t*b := Nat.le_mul_of_pos_left _ ht
        refine ⟨b,t,hb,ht,by dsimp only [b] at *; omega,?_,?_⟩
        · apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
          obtain ⟨y,hy⟩ := show 2 ∣ t*b from dvd_mul_of_dvd_right (dvd_mul_right _ _) _
          rw [hy]
          omega
        · apply Int.modEq_iff_dvd.mpr
          refine ⟨2*z-d,?_⟩
          push_cast
          linear_combination -(b:ℤ)*he
    intro hf
    obtain ⟨B,hB⟩ := (hf.image subdiagramCount).bddAbove
    obtain ⟨b,t,hb,ht,hlarge,hodd,hmod⟩ := hex B
    let μ := hookDiagram b (t-1) hb
    have hC : subdiagramCount μ = t*b+1 := by
      rw [(hookDiagram_moments b (t-1) hb).1,Nat.sub_add_cancel ht,add_comm,mul_comm b]
    have hD := hook_tailBase_double_modEq b t hb ht
    change 2*(tailBase μ:ℤ) ≡ (b:ℤ)+1 [ZMOD (subdiagramCount μ:ℤ)] at hD
    have hscaled := hD.mul_left (d:ℤ)
    rw [mul_left_comm (d:ℤ) 2,hC] at hscaled
    have hcancel := Int.ModEq.cancel_left_div_gcd (by positivity : 0 < ((t*b+1:ℕ):ℤ))
      (hscaled.trans hmod)
    have hG : Int.gcd ((t*b+1:ℕ):ℤ) 2 = 1 := by
      rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
      exact hodd.gcd_eq_one
    rw [hG,Int.ofNat_one,Int.ediv_one,← hC] at hcancel
    have hμ : μ ∈ T := ⟨⟨b,t-1,hb,rfl⟩,hcancel⟩
    exact hlarge.not_ge (hC ▸ hB (Set.mem_image_of_mem _ hμ))


section MixedCubicPowerCofactors

open Filter in
/-- An odd base can supply growing cubic fibers even with a growing cofactor.
For a fixed coprime cofactor base, it is enough that its exponents eventually
be divisible by every fixed positive integer. -/
theorem tendsto_cubicArmRepresentations_along_mixed_powers {ι : Type*} {l : Filter ι}
    {E F : ι → ℕ} {A B : ℕ} (hA : Odd A) (hA3 : 3 ≤ A) (hB : Odd B)
    (hAB : A.Coprime B) (hAB₁ : (A-1).Coprime B)
    (hE : Tendsto E l atTop) (hF : ∀ d : ℕ, 0 < d → ∀ᶠ i in l, d ∣ F i) :
    Tendsto (fun i => (cubicArmRepresentations ((B^F i*A^E i+1)/2)).ncard) l atTop := by
  classical
  have hBp : 0 < B := by have := Nat.odd_iff.mp hB; omega
  have hφ : 0 < B.totient := Nat.totient_pos.mpr hBp
  have hAp : 0 < A := by omega
  apply tendsto_atTop.mpr
  intro K
  let M (j : ℕ) := B.totient*j+1
  let S := (Finset.range K).image M
  have hM : Function.Injective M := by
    intro x y h
    apply Nat.eq_of_mul_eq_mul_left hφ
    exact Nat.add_right_cancel h
  have hcard : S.card = K := by
    rw [Finset.card_image_of_injective _ hM,Finset.card_range]
  have step (m : ℕ) (hm : m ∈ S) : ∀ᶠ i in l, 0 < m ∧ 2*m < E i ∧ A^m-1 ∣ B^F i-1 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    let q := A^(M j)-1
    have hmj : 0 < M j := Nat.succ_pos _
    have ha : A ≤ A^(M j) := by
      have ht := Nat.pow_le_pow_right hAp hmj
      simpa only [pow_one] using ht
    have hq : 0 < q := by dsimp only [q]; omega
    have hmod : A^(M j) ≡ A [MOD B] := by
      dsimp only [M]
      rw [pow_succ,pow_mul]
      simpa only [one_pow,one_mul] using ((Nat.ModEq.pow_totient hAB).pow j).mul_right A
    have hqmod : q ≡ A-1 [MOD B] := by
      apply Nat.ModEq.add_right_cancel' 1
      simpa only [q,Nat.sub_add_cancel hmj,Nat.sub_add_cancel (by omega : 1 ≤ A),
        Nat.sub_add_cancel (show 1 ≤ A^(M j) by omega)] using hmod
    have hc : B.Coprime q := (coprime_of_modEq_right hqmod hAB₁).symm
    have hEuler := Nat.ModEq.pow_totient hc
    filter_upwards [tendsto_atTop.mp hE (2*M j+1),hF q.totient (Nat.totient_pos.mpr hq)] with i hi hd
    obtain ⟨s,hs⟩ := hd
    have heq : B^F i ≡ 1 [MOD q] := by
      rw [hs,pow_mul]
      simpa only [one_pow] using hEuler.pow s
    have hpow : 1 ≤ B^F i := Nat.one_le_pow _ _ hBp
    exact ⟨hmj,hi, (Nat.modEq_iff_dvd' hpow).mp heq.symm⟩
  filter_upwards [(Filter.eventually_all_finset S).mpr step] with i hi
  have hD : 0 < B^F i := pow_pos hBp _
  have hodd : Odd (B^F i*A^E i) := hB.pow.mul hA.pow
  have hn : 2*((B^F i*A^E i+1)/2) = B^F i*A^E i+1 := by
    have := Nat.odd_iff.mp hodd
    omega
  exact hcard.symm ▸ cubicArmRepresentations_ge_of_power_cofactor hA hA3 hD hn S hi

/-- The two exponents differ by one, so at distinct odd prime bases the odd
predecessor of the target is never itself a proper power. -/
theorem tendsto_cubicArmRepresentations_along_two_prime_factorial_powers {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) :
    Filter.Tendsto (fun i : ℕ =>
      (cubicArmRepresentations ((q^i.factorial*p^(i.factorial+1)+1)/2)).ncard)
      Filter.atTop Filter.atTop := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hpqcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun hc =>
    (ne_of_lt hpq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp hc))
  have hpcop : (p-1).Coprime q := (hq.coprime_iff_not_dvd.mpr (fun hd =>
    (not_le_of_gt (show p-1 < q by omega)) (Nat.le_of_dvd (by omega) hd))).symm
  apply tendsto_cubicArmRepresentations_along_mixed_powers hpodd hp3 hqodd hpqcop hpcop
  · exact Filter.tendsto_atTop_atTop.mpr fun k =>
      ⟨k,fun i hi => (hi.trans (Nat.self_le_factorial _)).trans (Nat.le_succ _)⟩
  · intro d hd
    filter_upwards [Filter.eventually_ge_atTop d] with i hi
    exact Nat.dvd_factorial hd hi

end MixedCubicPowerCofactors

section PrimeMovingCubicFibers

/-- In every reduced class, arbitrarily large prime targets have as many
cubic representations as desired with third coordinate two and with both
factor periods above any prescribed cutoff. -/
theorem exists_prime_in_class_with_moving_cubic_fibers {M r : ℕ}
    (hM : 0 < M) (hr : r.Coprime M) (K B X : ℕ) :
    ∃ n > X, n.Prime ∧ n ≡ r [MOD M] ∧
      K ≤ {z ∈ cubicArmRepresentations n | z.2.2 = 2 ∧ B < 2*z.1+1}.ncard := by
  classical
  let P : Set ℕ := {p | p.Prime ∧ max (max B M) 2 < p}
  have hP : P.Infinite := by
    intro hfin
    obtain ⟨U,hU⟩ := hfin.bddAbove
    let C := max (max B M) 2
    obtain ⟨p,hd,hp⟩ := Nat.exists_infinite_primes (max (C+1) (U+1))
    have hm : p ∈ P := ⟨hp, (Nat.lt_succ_self C).trans_le ((le_max_left _ _).trans hd)⟩
    have hpU := (le_max_right (C+1) (U+1)).trans hd
    exact (Nat.not_succ_le_self U) (hpU.trans (hU hm))
  obtain ⟨S,hS,hcard⟩ := hP.exists_subset_card_eq K
  let Q := ∏ p ∈ S, p
  have hQ : 0 < Q := Finset.prod_pos fun p h => (hS h).1.pos
  have hpM (p : ℕ) (hp : p ∈ S) : p.Coprime M := by
    obtain ⟨hpp,hlt⟩ := hS hp
    exact hpp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt (show M<p by omega)) (Nat.le_of_dvd hM h)
  have hMQ : M.Coprime Q := Nat.coprime_prod_right_iff.mpr (fun p hp => (hpM p hp).symm)
  have h2Q : (2:ℕ).Coprime Q := Nat.coprime_prod_right_iff.mpr fun p hp => by
    obtain ⟨hpp,hlt⟩ := hS hp
    exact (hpp.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt (show 2<p by omega)) (Nat.le_of_dvd (by decide) h)).symm
  have h4Q : (4:ℕ).Coprime Q := by
    simpa only [show (2:ℕ)^2 = 4 by decide] using h2Q.pow_left 2
  obtain ⟨v,hv⟩ := exists_linear_modEq 0 4 1 Q hQ h4Q
  have hv' : v*4 ≡ 1 [MOD Q] := by simpa only [zero_add] using hv
  let a := Nat.chineseRemainder hMQ r v
  have haM : a.val.Coprime M := coprime_of_modEq_right a.property.1 hr
  have hav : a.val ≡ v [MOD Q] := a.property.2
  have haQ : a.val.Coprime Q := coprime_of_modEq_right hav (Nat.coprime_of_mul_modEq_one 4 hv')
  have hacop : a.val.Coprime (M*Q) := Nat.coprime_mul_iff_right.mpr ⟨haM,haQ⟩
  obtain ⟨n,hn,hprime,hnmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max X (Q^2+1))
    (Nat.mul_pos hM hQ).ne' hacop
  have hnM : n ≡ r [MOD M] := (hnmod.of_dvd (dvd_mul_right M Q)).trans a.property.1
  have hnQ : n*4 ≡ 1 [MOD Q] := ((hnmod.of_dvd (dvd_mul_left Q M)).trans hav).mul_right 4 |>.trans hv'
  have hnpos : 0 < n := hprime.pos
  have hdQ : Q ∣ 4*n-1 := by
    rw [mul_comm 4 n]
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ n*4)).mp hnQ.symm
  let F := {z ∈ cubicArmRepresentations n | z.2.2 = 2 ∧ B < 2*z.1+1}
  let : Finite F := ((cubicArmRepresentations_finite n).subset fun _ hz => hz.1).to_subtype
  let other (p : (S : Set ℕ)) := (4*n-1)/p.val
  have hfac (p : (S : Set ℕ)) : p.val*other p=4*n-1 := Nat.mul_div_cancel'
    ((Finset.dvd_prod_of_mem id p.property).trans hdQ)
  have hlt (p : (S : Set ℕ)) : p.val < other p := by
    by_contra! h
    have hle : p.val ≤ Q := Nat.le_of_dvd hQ (Finset.dvd_prod_of_mem id p.property)
    have hp2 : p.val*p.val ≤ Q^2 := by simpa only [pow_two] using Nat.mul_le_mul hle hle
    have hh := (Nat.mul_le_mul_left p.val h).trans hp2
    rw [hfac] at hh
    omega
  let b (p : (S : Set ℕ)) := (p.val-1)/2
  let c (p : (S : Set ℕ)) := (other p-1)/2
  have hp' (p : (S : Set ℕ)) : p.val=2*b p+1 := by
    have he := (odd_factor_pair_sum_mod_four hnpos (hfac p)).1
    dsimp only [b]
    omega
  have hx' (p : (S : Set ℕ)) : other p=2*c p+1 := by
    have he := (odd_factor_pair_sum_mod_four hnpos (hfac p)).2.1
    dsimp only [c]
    omega
  have hrepr (p : (S : Set ℕ)) : (b p,c p,2) ∈ F := by
    have hp := (hS p.property).2
    have hl := hlt p
    rw [hp',hx'] at hl
    have hfac' := hfac p
    rw [hp',hx'] at hfac'
    have hsum : 2*n = 1+b p+c p+b p*c p*2 := by
      have he : (2*b p+1)*(2*c p+1)=2*(1+b p+c p+b p*c p*2)-1 := by
        have h : (2*b p+1)*(2*c p+1)+1=2*(1+b p+c p+b p*c p*2) := by ring
        omega
      rw [he] at hfac'
      omega
    have hpar : (b p+c p)%2=1 := by
      have he : b p*c p*2=2*(b p*c p) := by ring
      rw [he] at hsum
      omega
    have hB : B < 2*b p+1 := by rw [← hp']; exact (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hp)
    refine ⟨?_,rfl,hB⟩
    change 0 < b p ∧ b p < c p ∧ (b p+c p)%2=1 ∧ 0 < (2:ℕ) ∧
      2*n = 1+b p+c p+b p*c p*2
    refine ⟨?_,by omega,hpar,by decide,hsum⟩
    rw [hp'] at hp
    omega
  let f (p : (S : Set ℕ)) : F := ⟨(b p,c p,2),hrepr p⟩
  have hf : Function.Injective f := by
    intro p q h
    have he : b p=b q := congrArg (fun z : F => z.val.1) h
    exact Subtype.ext ((hp' p).trans (he ▸ (hp' q).symm))
  refine ⟨n,(le_max_left _ _).trans_lt hn,hprime,hnM,?_⟩
  simpa only [Nat.card_coe_set_eq,Set.ncard_coe_finset,hcard,F] using Nat.card_le_card_of_injective f hf

/-- A prime sequence tending to minus one modulo every fixed modulus
can still have arbitrarily many cubic representations whose periods grow. -/
theorem exists_prime_sequence_with_moving_cubic_fibers :
    ∃ f : ℕ → ℕ, ∀ i, i < f i ∧ (f i).Prime ∧
      f i ≡ i.factorial-1 [MOD i.factorial] ∧
      i ≤ {z ∈ cubicArmRepresentations (f i) | z.2.2=2 ∧ i<2*z.1+1}.ncard := by
  have hex (i : ℕ) : ∃ n > i, n.Prime ∧ n ≡ i.factorial-1 [MOD i.factorial] ∧
      i ≤ {z ∈ cubicArmRepresentations n | z.2.2=2 ∧ i<2*z.1+1}.ncard := by
    let M := i.factorial
    have hM : 0 < M := Nat.factorial_pos _
    have hcop : (M-1).Coprime M := by
      rw [← Nat.sub_add_cancel hM]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact exists_prime_in_class_with_moving_cubic_fibers hM hcop i i i
  choose f hf using hex
  exact ⟨f,hf⟩

end PrimeMovingCubicFibers


section CubicFactorLoads

private theorem cubicArmRepresentation_of_ordered_factors_even
    {n t x y : ℕ} (hn : 0 < n) (ht : 0 < t) (hEven : Even t) (hx : 1 < x) (hxy : x < y)
    (hxmod : x ≡ 1 [MOD t]) (hymod : y ≡ 1 [MOD t]) (hf : x*y=t*(2*n-1)+1) :
    ∃ b c : ℕ, x=t*b+1 ∧ y=t*c+1 ∧ (b,c,t) ∈ cubicArmRepresentations n := by
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hx.le).mp hxmod.symm
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' (hx.trans hxy).le).mp hymod.symm
  have hxb : x=t*b+1 := by omega
  have hyc : y=t*c+1 := by omega
  have hbc : b < c := by
    by_contra! hh
    have he := Nat.mul_le_mul_left t hh
    omega
  have hbpos : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero,zero_add] at hxb
    omega
  have he : 2*n = 1+b+c+b*c*t := by
    have hcalc : t*(2*n-1)+1 = t*(b+c+b*c*t)+1 := by
      rw [← hf,hxb,hyc]
      ring
    have hcancel := Nat.add_right_cancel hcalc
    have hh := Nat.eq_of_mul_eq_mul_left ht hcancel
    omega
  refine ⟨b,c,hxb,hyc,hbpos,hbc,?_,ht,he⟩
  obtain ⟨s,hs⟩ := hEven
  have heven : b*c*t = 2*(b*c*s) := by rw [hs]; ring
  rw [heven] at he
  change (b+c)%2=1
  omega

/-- For even `t`, each nontrivial unit divisor of `t(2n-1)+1` gives a cubic
representation, with only the order of the two factors forgotten. -/
theorem cubic_factor_divisors_le_twice_representations {n t : ℕ}
    (hn : 0 < n) (ht : 0 < t) (hEven : Even t) (S : Finset ℕ)
    (hS : ∀ d ∈ S, 1 < d ∧ d ∣ t*(2*n-1)+1 ∧
      d ≡ 1 [MOD t] ∧ 1 < (t*(2*n-1)+1)/d) :
    S.card ≤ 2*{z ∈ cubicArmRepresentations n | z.2.2=t}.ncard := by
  classical
  let Y := t*(2*n-1)+1
  let T := {z ∈ cubicArmRepresentations n | z.2.2=t}
  let : Finite T := ((cubicArmRepresentations_finite n).subset fun _ h => h.1).to_subtype
  let x (d : (S:Set ℕ)) := min d.val (Y/d.val)
  let y (d : (S:Set ℕ)) := max d.val (Y/d.val)
  have factors (d : (S:Set ℕ)) : 1 < x d ∧ x d < y d ∧
      x d ≡ 1 [MOD t] ∧ y d ≡ 1 [MOD t] ∧ x d*y d=Y := by
    obtain ⟨hd,hy,hmod,hq⟩ := hS _ d.property
    have hdprod : d.val*(Y/d.val)=Y := Nat.mul_div_cancel' hy
    have he : Y ≡ 1 [MOD t] := by
      dsimp only [Y]
      simpa only [add_comm,mul_comm] using modEq_add_mul_right 1 (2*n-1) t
    have hh : d.val*(Y/d.val) ≡ 1 [MOD t] := by rw [hdprod]; exact he
    have hm := (hmod.mul_right (Y/d.val)).symm.trans hh
    rw [one_mul] at hm
    have hne : d.val ≠ Y/d.val := by
      intro hdq
      have hy' : d.val = t*((d.val-1)/t)+1 := by
        have hv := (Nat.modEq_iff_dvd' hd.le).mp hmod.symm
        have hv' := Nat.mul_div_cancel' hv
        omega
      have hc : d.val*d.val =Y := (congrArg (d.val*·) hdq).trans hdprod
      let b := (d.val-1)/t
      have hE : t*(2*n-1)+1=t*(b+b+b*b*t)+1 := by
        change Y = _
        rw [← hc,hy']
        ring
      have hN := Nat.eq_of_mul_eq_mul_left ht (Nat.add_right_cancel hE)
      obtain ⟨u,hu⟩ := hEven
      have ho : b*b*t=2*(b*b*u) := by rw [hu]; ring
      rw [ho] at hN
      omega
    dsimp only [x,y]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le,max_eq_right h.le]
      exact ⟨hd,h,hmod,hm,hdprod⟩
    · rw [min_eq_right h.le,max_eq_left h.le,mul_comm (Y/d.val)]
      exact ⟨hq,h,hm,hmod,hdprod⟩
  have hex (d : (S:Set ℕ)) : ∃ b c : ℕ, x d=t*b+1 ∧ y d=t*c+1 ∧ (b,c,t) ∈ T := by
    obtain ⟨hx,hl,hm,hm',hf⟩ := factors d
    obtain ⟨b,c,hb,hc,he⟩ := cubicArmRepresentation_of_ordered_factors_even hn ht hEven hx hl hm hm' hf
    exact ⟨b,c,hb,hc,he,rfl⟩
  choose b c he using hex
  let f (d : (S:Set ℕ)) : Bool × T :=
    (decide (d.val ≤ Y/d.val),⟨(b d,c d,t),(he d).2.2⟩)
  have hf : Function.Injective f := by
    intro d g heq
    have hb : b d=b g := congrArg (fun a : Bool × T => a.2.val.1) heq
    have hc : c d=c g := congrArg (fun a : Bool × T => a.2.val.2.1) heq
    have hside : decide (d.val ≤ Y/d.val) = decide (g.val ≤ Y/g.val) := congrArg Prod.fst heq
    have hx : x d=x g := (he d).1.trans (hb ▸ (he g).1.symm)
    have hy : y d=y g := (he d).2.1.trans (hc ▸ (he g).2.1.symm)
    apply Subtype.ext
    by_cases h : d.val ≤ Y/d.val
    · have hg : g.val ≤ Y/g.val := of_decide_eq_true (hside.symm.trans (decide_eq_true h))
      simpa only [x,min_eq_left h,min_eq_left hg] using hx
    · have hg : ¬ g.val ≤ Y/g.val := of_decide_eq_false (hside.symm.trans (decide_eq_false h))
      simpa only [y,max_eq_left (le_of_not_ge h),max_eq_left (le_of_not_ge hg)] using hy
  have hBool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  simpa only [Nat.card_prod,hBool,Nat.card_coe_set_eq,Set.ncard_coe_finset,T] using
    Nat.card_le_card_of_injective f hf

/-- A value with many prime factors in the even-coefficient linear form
`t*(2n-1)+1` forces many exact cubic representations of `n`. -/
theorem cubic_fiber_ge_of_even_linear_form_factor_count {n t K : ℕ}
    (hn : 0 < n) (ht : 0 < t) (hEven : Even t)
    (h : t.totient*(2*K)+1 ≤ (t*(2*n-1)+1).primeFactorsList.length) :
    K ≤ {z ∈ cubicArmRepresentations n | z.2.2=t}.ncard := by
  classical
  let Y := t*(2*n-1)+1
  have hY : 0 < Y := Nat.succ_pos _
  have hYcop : Y.Coprime t := by
    exact coprime_of_modEq_right (by
      dsimp only [Y]
      simpa only [add_comm,mul_comm] using modEq_add_mul_right 1 (2*n-1) t) (Nat.coprime_one_left _)
  have hf : ∀ p ∈ Y.primeFactorsList, p.Coprime t := fun p hp =>
    hYcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactorsList hp)
  have hfilter : (Y.primeFactorsList.filter (fun p => decide (p.Coprime t))) = Y.primeFactorsList :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (hf p hp))
  obtain ⟨D,hD,he⟩ := exists_many_unit_divisors_with_large_quotient Y t 2 (2*K) 1
    hY ht (by decide) (hfilter.symm ▸ h)
  let S := D.erase 1
  have hS : 2*K ≤ S.card := by
    have hz := Finset.pred_card_le_card_erase (s := D) (a := 1)
    change D.card-1 ≤ S.card at hz
    omega
  have hw (d : ℕ) (hd : d ∈ S) : 1<d ∧ d∣Y ∧ d≡1 [MOD t] ∧ 1<Y/d := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hd
    obtain ⟨hp,hd,hm',hq⟩ := he d hm
    exact ⟨by omega,hd,hm',by omega⟩
  have hb := cubic_factor_divisors_le_twice_representations hn ht hEven S hw
  omega

/-- Any small full fiber bounds the number of prime factors of every
positive even-coefficient form `t*(2n-1)+1`. -/
theorem even_linear_form_factor_count_lt_of_small_fiber {n t K : ℕ}
    (hn : 0 < n) (ht : 0 < t) (hEven : Even t)
    (h : Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < K) :
    (t*(2*n-1)+1).primeFactorsList.length < t.totient*(2*K)+1 := by
  by_contra! hlarge
  have hsub : {z ∈ cubicArmRepresentations n | z.2.2=t} ⊆ cubicArmRepresentations n :=
    fun _ hz => hz.1
  have hcount := (Set.ncard_le_ncard hsub (cubicArmRepresentations_finite n)).trans
    (ncard_cubic_arm_representations_le n)
  exact h.not_ge ((cubic_fiber_ge_of_even_linear_form_factor_count hn ht hEven hlarge).trans hcount)

end CubicFactorLoads

section CubicDivisorFormula

/-- Canonical divisors for the cubic coefficient `t`. For even `t`, use
the smaller factor. For odd `t`, use the unique odd factor. -/
def cubicCoefficientDivisors (n t : ℕ) : Finset ℕ :=
  let Y := t*(2*n-1)+1
  Y.divisors.filter fun d =>
    1 < d ∧ 1 < Y/d ∧ d ≡ 1 [MOD t] ∧
      (if Even t then d < Y/d else Odd d)

private theorem cubicCoefficient_data_of_divisor
    {n t d : ℕ} (hn : 0 < n) (ht : 0 < t) (hd : d ∈ cubicCoefficientDivisors n t) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ d=t*b+1 ∧ (t*(2*n-1)+1)/d=t*c+1 ∧
      2*n=1+b+c+b*c*t ∧ (b+c)%2=1 := by
  let Y := t*(2*n-1)+1
  change d ∈ (Y.divisors.filter _) at hd
  obtain ⟨hdiv, hd1, hy1, hdm, hor⟩ := Finset.mem_filter.mp hd
  have hdvd := (Nat.mem_divisors.mp hdiv).1
  let y := Y/d
  have hdy : d*y=Y := Nat.mul_div_cancel' hdvd
  have hYm : Y ≡ 1 [MOD t] := by
    dsimp only [Y]
    simpa only [add_comm,mul_comm] using modEq_add_mul_right 1 (2*n-1) t
  have hym : y ≡ 1 [MOD t] := by
    have hz : d*y ≡ 1 [MOD t] := hdy ▸ hYm
    simpa only [one_mul] using (hdm.mul_right y).symm.trans hz
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hd1.le).mp hdm.symm
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' hy1.le).mp hym.symm
  have hbd : d=t*b+1 := by omega
  change 1 < y at hy1
  change y - 1 = t*c at hc
  have hcy : y=t*c+1 := by omega
  have hbpos : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hbd; omega
  have hcpos : 0 < c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hcy; omega
  have he : 2*n=1+b+c+b*c*t := by
    have hN : Y=t*(b+c+b*c*t)+1 := by rw [← hdy,hbd,hcy]; ring
    have hcancel := Nat.eq_of_mul_eq_mul_left ht (Nat.add_right_cancel hN)
    omega
  have hEvenProd : Even (b*c*t) := by
    by_cases h : Even t
    · exact Nat.even_mul.mpr (Or.inr h)
    · have hodd : Odd d := by simpa only [if_neg h] using hor
      rw [hbd,Nat.odd_add_one,Nat.not_odd_iff_even,Nat.even_mul,or_iff_right h] at hodd
      exact Nat.even_mul.mpr (Or.inl (Nat.even_mul.mpr (Or.inl hodd)))
  obtain ⟨z,hz⟩ := hEvenProd
  exact ⟨b,c,hbpos,hcpos,hbd,hcy,he,by omega⟩

/-- The exact contribution of every positive coefficient to the cubic fiber
is a divisor count in one specified residue class. -/
theorem ncard_cubicArmRepresentations_coefficient_eq_divisors {n t : ℕ}
    (hn : 0 < n) (ht : 0 < t) :
    {z ∈ cubicArmRepresentations n | z.2.2=t}.ncard = (cubicCoefficientDivisors n t).card := by
  classical
  let T := {z ∈ cubicArmRepresentations n | z.2.2=t}
  let D := cubicCoefficientDivisors n t
  let Y := t*(2*n-1)+1
  let f (z : T) : ℕ :=
    if Even t ∨ Even z.val.1 then t*z.val.1+1 else t*z.val.2.1+1
  have hconstruct {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
      (h : 2*n=1+b+c+b*c*t)
      (ho : if Even t then t*b+1 < t*c+1 else Odd (t*b+1)) :
      t*b+1 ∈ D := by
    have hbc : Y=(t*b+1)*(t*c+1) := by
      dsimp only [Y]
      rw [show 2*n-1=b+c+b*c*t by omega]
      ring
    have hb1 : 1 < t*b+1 := by have := Nat.mul_pos ht hb; omega
    have hc1 : 1 < t*c+1 := by have := Nat.mul_pos ht hc; omega
    have hquot : Y/(t*b+1)=t*c+1 := by rw [hbc,Nat.mul_div_cancel_left _ (by omega)]
    have hmod : t*b+1 ≡ 1 [MOD t] := by
      simpa only [add_comm,mul_comm] using modEq_add_mul_right 1 b t
    change t*b+1 ∈ (Y.divisors.filter _)
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨⟨_,hbc⟩,by dsimp [Y]; omega⟩, hb1, ?_, hmod, ?_⟩
    · change 1 < Y/(t*b+1)
      rwa [hquot]
    · change if Even t then t*b+1 < Y/(t*b+1) else Odd (t*b+1)
      rwa [hquot]
  have hf (z : T) : f z ∈ D := by
    rcases z with ⟨⟨b,c,L⟩,hz⟩
    obtain ⟨⟨hb,hbc,hodd,_,he⟩,hLt⟩ := hz
    change L=t at hLt
    subst L
    change (if Even t ∨ Even b then t*b+1 else t*c+1) ∈ D
    have hc := hb.trans hbc
    change (b+c)%2=1 at hodd
    by_cases h : Even t
    · rw [if_pos (Or.inl h)]
      apply hconstruct hb hc he
      rw [if_pos h]
      exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hbc ht)
    · by_cases hbEven : Even b
      · rw [if_pos (Or.inr hbEven)]
        exact hconstruct hb hc he (by
          rw [if_neg h,Nat.odd_add_one,Nat.not_odd_iff_even]
          exact Nat.even_mul.mpr (Or.inr hbEven))
      · rw [if_neg (not_or.mpr ⟨h,hbEven⟩)]
        have hcEven : Even c := by
          rw [Nat.even_iff] at hbEven ⊢
          omega
        exact hconstruct hc hb (by rw [he]; ring) (by
          rw [if_neg h,Nat.odd_add_one,Nat.not_odd_iff_even]
          exact Nat.even_mul.mpr (Or.inr hcEven))
  let F (z : T) : (D : Set ℕ) := ⟨f z,hf z⟩
  have hsort (z : T) :
      (min (f z) (Y/f z),max (f z) (Y/f z))=(t*z.val.1+1,t*z.val.2.1+1) := by
    rcases z with ⟨⟨b,c,L⟩,hz⟩
    obtain ⟨⟨hb,hbc,_,_,he⟩,hLt⟩ := hz
    change L=t at hLt
    subst L
    change (min (if Even t ∨ Even b then t*b+1 else t*c+1)
        (Y/(if Even t ∨ Even b then t*b+1 else t*c+1)),
      max (if Even t ∨ Even b then t*b+1 else t*c+1)
        (Y/(if Even t ∨ Even b then t*b+1 else t*c+1)))=_
    change 2*n=1+b+c+b*c*t at he
    have hbc' : t*b+1 ≤ t*c+1 := Nat.succ_le_succ (Nat.mul_le_mul_left t hbc.le)
    have hY : Y=(t*b+1)*(t*c+1) := by
      dsimp only [Y]
      rw [show 2*n-1=b+c+b*c*t by omega]
      ring
    split
    · rw [hY,Nat.mul_div_cancel_left _ (by omega),min_eq_left hbc',max_eq_right hbc']
    · rw [hY,Nat.mul_div_cancel _ (by omega),min_eq_right hbc',max_eq_left hbc']
  have hinj : Function.Injective F := by
    intro u v huv
    have hd : f u=f v := congrArg Subtype.val huv
    have hp := (hsort u).symm.trans (hd ▸ hsort v)
    have hb := Nat.eq_of_mul_eq_mul_left ht (Nat.add_right_cancel (congrArg Prod.fst hp))
    have hc := Nat.eq_of_mul_eq_mul_left ht (Nat.add_right_cancel (congrArg Prod.snd hp))
    exact Subtype.ext (Prod.ext hb (Prod.ext hc (u.property.2.trans v.property.2.symm)))
  have hsurj : Function.Surjective F := by
    intro ⟨d,hd⟩
    obtain ⟨b,c,hb,hc,hbd,hcy,he,ho⟩ := cubicCoefficient_data_of_divisor hn ht hd
    obtain ⟨_, _, _, _, hor⟩ := Finset.mem_filter.mp hd
    have hor' : if Even t then t*b+1<t*c+1 else Odd (t*b+1) := by
      rw [← hcy,← hbd]
      exact hor
    have hne : b ≠ c := by intro h; subst c; omega
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨⟨(b,c,t),⟨hb,h,ho,ht,he⟩,rfl⟩,Subtype.ext ?_⟩
      change (if Even t ∨ Even b then t*b+1 else t*c+1)=d
      rw [if_pos ?_,hbd]
      by_cases hEven : Even t
      · exact Or.inl hEven
      · rw [if_neg hEven,Nat.odd_add_one,Nat.not_odd_iff_even,Nat.even_mul,or_iff_right hEven] at hor'
        exact Or.inr hor'
    · refine ⟨⟨(c,b,t),⟨hc,h,by simpa only [add_comm] using ho,ht,by rw [he]; ring⟩,rfl⟩,Subtype.ext ?_⟩
      change (if Even t ∨ Even c then t*c+1 else t*b+1)=d
      rw [if_neg ?_,hbd]
      have hEven : ¬ Even t := by
        intro htEven
        rw [if_pos htEven] at hor'
        exact hor'.not_ge (Nat.succ_le_succ (Nat.mul_le_mul_left t h.le))
      rw [if_neg hEven,Nat.odd_add_one,Nat.not_odd_iff_even,Nat.even_mul,or_iff_right hEven] at hor'
      refine not_or.mpr ⟨hEven, ?_⟩
      rw [Nat.even_iff] at hor' ⊢
      omega
  simpa only [Nat.card_coe_set_eq,Set.ncard_coe_finset,T,D] using
    Nat.card_congr (Equiv.ofBijective F ⟨hinj,hsurj⟩)


/-- The entire cubic fiber is a finite sum of the individual divisor counts. -/
theorem ncard_cubicArmRepresentations_eq_divisor_sum (n : ℕ) :
    (cubicArmRepresentations n).ncard =
      ∑ t ∈ Finset.range n, (cubicCoefficientDivisors n t).card := by
  classical
  let T := cubicArmRepresentations n
  let F (t : Fin n) := {z ∈ T | z.2.2=t.val}
  let (t : Fin n) : Finite (F t) :=
    ((cubicArmRepresentations_finite n).subset fun _ hz => hz.1).to_subtype
  have ht (z : T) : z.val.2.2 < n := by
    obtain ⟨hb,hbc,_,hL,he⟩ := z.property
    have hc : 2 ≤ z.val.2.1 := by omega
    have hbc' : 2 ≤ z.val.1*z.val.2.1 :=
      hc.trans (by simpa only [one_mul] using Nat.mul_le_mul_right z.val.2.1 (show 1 ≤ z.val.1 from hb))
    have hle := Nat.mul_le_mul_right z.val.2.2 hbc'
    omega
  let g (p : Σ t, F t) : T := ⟨p.2.val,p.2.property.1⟩
  have hg : Function.Bijective g := by
    refine ⟨?_,fun z => ⟨⟨⟨z.val.2.2,ht z⟩,z.val,z.property,rfl⟩,rfl⟩⟩
    rintro ⟨i,z⟩ ⟨j,w⟩ h
    have hval : z.val=w.val := congrArg Subtype.val h
    have ht' := z.property.2.symm.trans ((congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hval).trans w.property.2)
    refine Sigma.ext (Fin.ext ht') ((Subtype.heq_iff_coe_eq (fun x => ?_)).2 hval)
    change (x ∈ T ∧ x.2.2=i.val) ↔ (x ∈ T ∧ x.2.2=j.val)
    rw [ht']
  change Nat.card T = _
  rw [Nat.card_congr (Equiv.ofBijective g hg).symm, Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun t => (cubicCoefficientDivisors n t).card)]
  apply Finset.sum_congr rfl
  intro t _
  rcases Nat.eq_zero_or_pos t.val with he | hp
  · have hzero : IsEmpty (F t) := ⟨fun z => (Nat.ne_of_gt z.property.1.2.2.2.1)
      (z.property.2.trans he)⟩
    rw [Nat.card_of_isEmpty, he, eq_comm, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hY,hd1,_,_,_⟩ := Finset.mem_filter.mp hd
    have hdvd : d ∣ 1 := by simpa using (Nat.mem_divisors.mp hY).1
    exact hd1.ne' (Nat.dvd_one.mp hdvd)
  · have hn : 0 < n := Nat.zero_lt_of_lt t.isLt
    exact ncard_cubicArmRepresentations_coefficient_eq_divisors hn hp

/-- For an odd coefficient only the odd prime factors enter the budget,
and the even complementary factor keeps the orientation unique. -/
theorem cubic_fiber_ge_of_odd_linear_form_odd_factor_count {n t K : ℕ}
    (hn : 0 < n) (ht : 0 < t) (htOdd : Odd t)
    (h : t.totient*K ≤ (ordCompl[2] (t*(2*n-1)+1)).primeFactorsList.length) :
    K ≤ {z ∈ cubicArmRepresentations n | z.2.2=t}.ncard := by
  classical
  let Y := t*(2*n-1)+1
  let P := ordProj[2] Y
  let M := ordCompl[2] Y
  have hY : 0 < Y := Nat.succ_pos _
  have hM : 0 < M := Nat.ordCompl_pos 2 hY.ne'
  have hMY : M ∣ Y := Nat.ordCompl_dvd Y 2
  have hMt : M.Coprime t := by
    have hYm : Y ≡ 1 [MOD t] := by
      dsimp only [Y]
      simpa only [add_comm,mul_comm] using modEq_add_mul_right 1 (2*n-1) t
    exact (coprime_of_modEq_right hYm (Nat.coprime_one_left _)).coprime_dvd_left hMY
  have hYP : P*M=Y := Nat.ordProj_mul_ordCompl_eq_self Y 2
  have hP : 2 ≤ P := by
    have hN : Odd (2*n-1) := ⟨n-1,by omega⟩
    have hYEven : Even Y := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr (htOdd.mul hN))
    have hdvd : 2^1 ∣ Y := by simpa only [pow_one] using even_iff_two_dvd.mp hYEven
    have hp := (Nat.prime_two.pow_dvd_iff_dvd_ordProj hY.ne').mp hdvd
    exact Nat.le_of_dvd (Nat.ordProj_pos _ _) (by simpa only [pow_one] using hp)
  have hfilter : (M.primeFactorsList.filter (fun p => decide (p.Coprime t))) = M.primeFactorsList :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true
      (hMt.coprime_dvd_left (Nat.dvd_of_mem_primeFactorsList hp)))
  obtain ⟨U,hU,hu⟩ := exists_many_unit_divisors_with_large_quotient M t 1 K 0
    hM ht (by decide) (by simpa only [zero_add,add_zero,hfilter] using h)
  have hsub : U.erase 1 ⊆ cubicCoefficientDivisors n t := by
    intro d hd
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hd
    obtain ⟨hpos,hdiv,hmod,_⟩ := hu d hm
    have hdy := hdiv.trans hMY
    have hodd : Odd d := Nat.not_even_iff_odd.mp (fun he =>
      Nat.not_dvd_ordCompl Nat.prime_two hY.ne' ((even_iff_two_dvd.mp he).trans hdiv))
    have hquot : P ≤ Y/d := (Nat.le_div_iff_mul_le hpos).mpr (by
      rw [← hYP]
      exact Nat.mul_le_mul_left P (Nat.le_of_dvd hM hdiv))
    change d ∈ Y.divisors.filter _
    have hquot' : 1 < (t*(2*n-1)+1)/d := by change 1 < Y/d; omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdy,hY.ne'⟩,by omega,hquot',hmod,
      by simpa only [if_neg (Nat.not_even_iff_odd.mpr htOdd)] using hodd⟩
  have hbound := Finset.card_le_card hsub
  have herase := Finset.pred_card_le_card_erase (s := U) (a := 1)
  rw [ncard_cubicArmRepresentations_coefficient_eq_divisors hn ht]
  omega

/-- A small full fiber limits the odd factor count for every odd coefficient. -/
theorem odd_linear_form_odd_factor_count_lt_of_small_fiber {n t K : ℕ}
    (hn : 0 < n) (ht : 0 < t) (htOdd : Odd t)
    (h : Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} < K) :
    (ordCompl[2] (t*(2*n-1)+1)).primeFactorsList.length < t.totient*K := by
  by_contra! hlarge
  have hsub : {z ∈ cubicArmRepresentations n | z.2.2=t} ⊆ cubicArmRepresentations n :=
    fun _ hz => hz.1
  have hcount := (Set.ncard_le_ncard hsub (cubicArmRepresentations_finite n)).trans
    (ncard_cubic_arm_representations_le n)
  exact h.not_ge ((cubic_fiber_ge_of_odd_linear_form_odd_factor_count hn ht htOdd hlarge).trans hcount)

/-- Prime quotients of the small-coefficient forms near minus one force the
first factor of a cubic representation to come from the fixed part. -/
theorem cubic_small_coefficient_of_prime_quotients
    {n T b c t : ℕ} (hn : 0 < n) (h4 : 4 ∣ n+1) (htT : t ≤ T)
    (hprime : ∀ s : ℕ, 0 < s → s ≤ T → ∃ p : ℕ,
      p.Prime ∧ 3*s-1 < p ∧ s*(2*n-1)+1=(3*s-1)*p)
    (h : (b,c,t) ∈ cubicArmRepresentations n) :
    (b=1 ∧ t=1) ∨ (b=2 ∧ t=2) := by
  obtain ⟨hb,hbc,hpar,ht,he⟩ := h
  change 0 < b at hb
  change b < c at hbc
  change (b+c)%2=1 at hpar
  change 0 < t at ht
  change 2*n=1+b+c+b*c*t at he
  obtain ⟨p,hp,hmp,hY⟩ := hprime t ht htT
  let q := t*b+1
  let r := t*c+1
  let m := 3*t-1
  change m < p at hmp
  have hm : 0 < m := by dsimp [m]; omega
  have hq : 0 < q := Nat.succ_pos _
  have hqr : q < r := Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hbc ht)
  have hf : q*r=m*p := by
    change (t*b+1)*(t*c+1)=(3*t-1)*p
    rw [← hY,show 2*n-1=b+c+b*c*t by omega]
    ring
  have hpqr : p ∣ q*r := by rw [hf]; exact dvd_mul_left p m
  have hqm : q ∣ m := by
    rcases hp.dvd_mul.mp hpqr with hpq | hpr
    · obtain ⟨v,hv⟩ := hpq
      have hh : p*(v*r)=p*m := by rw [← mul_assoc,← hv,hf,mul_comm m p]
      have hvr := Nat.eq_of_mul_eq_mul_left hp.pos hh
      have hle : r ≤ m := Nat.le_of_dvd hm ⟨v,by simpa only [mul_comm r v] using hvr.symm⟩
      have hge : p ≤ q := Nat.le_of_dvd hq ⟨v,hv⟩
      omega
    · obtain ⟨v,hv⟩ := hpr
      have hh : p*(q*v)=p*m := by
        calc
          p*(q*v)=q*(p*v) := by ring
          _=m*p := by rw [← hv,hf]
          _=p*m := mul_comm _ _
      exact ⟨v,(Nat.eq_of_mul_eq_mul_left hp.pos hh).symm⟩
  have hqle := Nat.le_of_dvd hm hqm
  have hb2 : b ≤ 2 := by
    by_contra! h
    have hprod : t*3 ≤ t*b := Nat.mul_le_mul_left _ h
    change t*b+1 ≤ 3*t-1 at hqle
    omega
  have eqsum : b*m+(b+3)=3*q := by
    dsimp only [m,q]
    rw [Nat.mul_sub, Nat.mul_one]
    have hh : b ≤ b*(3*t) := by
      simpa only [mul_one] using Nat.mul_le_mul_left b (show 1 ≤ 3*t by omega)
    rw [← add_assoc, Nat.sub_add_cancel hh]
    ring
  have hdiv : q ∣ b+3 := by
    have hh := Nat.dvd_sub (dvd_mul_left q 3) (hqm.mul_left b)
    rwa [← eqsum,Nat.add_sub_cancel_left] at hh
  have hle := Nat.le_of_dvd (show 0 < b+3 by omega) hdiv
  have ht4 : t ≤ 4 := by
    have htb : t ≤ t*b := by simpa only [mul_one] using Nat.mul_le_mul_left t (show 1 ≤ b from hb)
    change t*b+1 ≤ b+3 at hle
    omega
  obtain ⟨j,hj⟩ := h4
  change t*b+1 ∣ b+3 at hdiv
  clear * - hb hb2 ht ht4 he hpar hdiv hj
  interval_cases b <;> interval_cases t <;> norm_num at hdiv <;> norm_num at he <;> norm_num at hpar <;> norm_num
  omega

/-- At every coefficient at least two, arbitrarily large prime targets in
every reduced class have as many cubic witnesses as desired with both
arms above a prescribed bound. -/
theorem exists_prime_in_class_with_cubic_fiber_at_coefficient {M r t : ℕ}
    (hM : 0 < M) (hr : r.Coprime M) (ht : 2 ≤ t) (K B X : ℕ) :
    ∃ n > X, n.Prime ∧ n ≡ r [MOD M] ∧
      K ≤ {z ∈ cubicArmRepresentations n | z.2.2=t ∧ B<z.1}.ncard := by
  classical
  have htpos : 0 < t := by omega
  let C := max (max M (2*t)) (t*B+1)
  let P : Set ℕ := {p | p.Prime ∧ C < p ∧ p ≡ 1 [MOD t]}
  have hP : P.Infinite := by
    intro hfin
    obtain ⟨U,hU⟩ := hfin.bddAbove
    obtain ⟨p,hle,hprime,hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max U C) (by omega : t ≠ 0) (Nat.coprime_one_left t)
    have hmem : p ∈ P := ⟨hprime,(le_max_right U C).trans_lt hle,hmod⟩
    exact (not_le_of_gt ((le_max_left U C).trans_lt hle)) (hU hmem)
  obtain ⟨S,hS,hcard⟩ := hP.exists_subset_card_eq K
  let Q := ∏ p ∈ S, p
  have hQ : 0 < Q := Finset.prod_pos fun p hp => (hS hp).1.pos
  have hcop {u : ℕ} (hu : 0 < u) (huC : u ≤ C) : u.Coprime Q :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      obtain ⟨hprime,hpC,_⟩ := hS hp
      exact (hprime.coprime_iff_not_dvd.mpr fun hd =>
        (not_le_of_gt (huC.trans_lt hpC)) (Nat.le_of_dvd hu hd)).symm
  have h2tC : 2*t ≤ C := (le_max_right M (2*t)).trans (le_max_left _ _)
  have hMQ : M.Coprime Q := hcop hM ((le_max_left M (2*t)).trans (le_max_left _ _))
  obtain ⟨v,hv⟩ := exists_linear_modEq 0 (2*t) (t-1) Q hQ (hcop (by omega) h2tC)
  have hv' : v*(2*t) ≡ t-1 [MOD Q] := by simpa only [zero_add] using hv
  have hvQ : v.Coprime Q := (Nat.coprime_mul_iff_left.mp
    (coprime_of_modEq_right hv' (hcop (by omega) ((by omega : t-1 ≤ 2*t).trans h2tC)))).1
  let a := Nat.chineseRemainder hMQ r v
  have ha : a.val.Coprime (M*Q) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_modEq_right a.property.1 hr,coprime_of_modEq_right a.property.2 hvQ⟩
  obtain ⟨n,hn,hnprime,hnmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max X (Q^2+1)) (Nat.mul_pos hM hQ).ne' ha
  have hnM : n ≡ r [MOD M] := (hnmod.of_dvd (dvd_mul_right M Q)).trans a.property.1
  have hnQ : n*(2*t) ≡ t-1 [MOD Q] :=
    (((hnmod.of_dvd (dvd_mul_left Q M)).trans a.property.2).mul_right (2*t)).trans hv'
  let Y := t*(2*n-1)+1
  have hY : Y+(t-1)=n*(2*t) := by
    dsimp only [Y]
    rw [Nat.mul_sub, mul_one]
    have hn1 : 1 ≤ 2*n := by have := hnprime.pos; omega
    have hh : t ≤ t*(2*n) := by simpa only [mul_one] using Nat.mul_le_mul_left t hn1
    calc
      t*(2*n)-t+1+(t-1)=t*(2*n)-t+t := by omega
      _=n*(2*t) := by rw [Nat.sub_add_cancel hh]; ring
  have hdQ : Q ∣ Y := by
    have hle : t-1 ≤ n*(2*t) := by rw [← hY]; omega
    have hh := (Nat.modEq_iff_dvd' hle).mp hnQ.symm
    rwa [← hY,Nat.add_sub_cancel] at hh
  have hYn : n ≤ Y := by
    dsimp only [Y]
    have hnpos := hnprime.pos
    have hnN : n ≤ 2*n-1 := by omega
    have ht1 : 1 ≤ t := by omega
    have hh : 2*n-1 ≤ t*(2*n-1) := by simpa only [one_mul] using Nat.mul_le_mul_right (2*n-1) ht1
    exact hnN.trans (hh.trans (Nat.le_succ _))
  have hex (p : (S : Set ℕ)) : ∃ b c : ℕ, p.val=t*b+1 ∧ B<b ∧
      (b,c,t) ∈ cubicArmRepresentations n := by
    obtain ⟨hprime,hpC,hmod⟩ := hS p.property
    have hpQ : p.val ∣ Q := Finset.dvd_prod_of_mem id p.property
    have hpY : p.val ∣ Y := hpQ.trans hdQ
    have hp1 := hprime.one_lt
    have hplt : p.val < Y/p.val := by
      by_contra! h
      have hpLe := Nat.le_of_dvd hQ hpQ
      have hP : p.val*p.val ≤ Q^2 := by simpa only [pow_two] using Nat.mul_le_mul hpLe hpLe
      have hh := (Nat.mul_le_mul_left p.val h).trans hP
      rw [Nat.mul_div_cancel' hpY] at hh
      have hlt : Q^2+1 < n := (le_max_right X _).trans_lt hn
      omega
    have hd : p.val ∈ cubicCoefficientDivisors n t := by
      change p.val ∈ Y.divisors.filter _
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpY,Nat.succ_ne_zero _⟩,
        hp1, ?_, hmod, ?_⟩
      · change 1 < Y/p.val
        exact hp1.trans hplt
      · change if Even t then p.val < Y/p.val else Odd p.val
        have hp2 : 2 < p.val := ((show 2 ≤ 2*t by omega).trans h2tC).trans_lt hpC
        by_cases hEven : Even t
        · simpa only [if_pos hEven] using hplt
        · simpa only [if_neg hEven] using hprime.odd_of_ne_two hp2.ne'
    obtain ⟨b,c,hb,_,hpb,hqc,he,hpar⟩ := cubicCoefficient_data_of_divisor hnprime.pos
      (by omega : 0 < t) hd
    have hbc : b < c := by
      change p.val < (t*(2*n-1)+1)/p.val at hplt
      rw [hqc,hpb] at hplt
      by_contra! h
      exact hplt.not_ge (Nat.succ_le_succ (Nat.mul_le_mul_left t h))
    have hB : B<b := by
      have hpB := (le_max_right (max M (2*t)) (t*B+1)).trans_lt hpC
      rw [hpb] at hpB
      by_contra! h
      exact hpB.not_ge (Nat.succ_le_succ (Nat.mul_le_mul_left t h))
    exact ⟨b,c,hpb,hB,hb,hbc,hpar,htpos,he⟩
  let F : Set (ℕ × ℕ × ℕ) := {z ∈ cubicArmRepresentations n | z.2.2=t ∧ B<z.1}
  let : Finite F := ((cubicArmRepresentations_finite n).subset fun _ hz => hz.1).to_subtype
  choose b c he using hex
  let f (p : (S : Set ℕ)) : F := ⟨(b p,c p,t),(he p).2.2,rfl,(he p).2.1⟩
  have hf : Function.Injective f := by
    intro p q heq
    have hh : b p=b q := congrArg (fun z : F => z.val.1) heq
    exact Subtype.ext ((he p).1.trans (hh ▸ (he q).1.symm))
  refine ⟨n,(le_max_left _ _).trans_lt hn,hnprime,hnM,?_⟩
  simpa only [Nat.card_coe_set_eq,Set.ncard_coe_finset,hcard,F] using Nat.card_le_card_of_injective f hf

/-- A sequence of prime targets tending profinitely to minus one supports
linearly many witnesses with both arms and the coefficient tending to infinity. -/
theorem exists_prime_sequence_with_growing_cubic_arms_and_coefficients :
    ∃ f : ℕ → ℕ, ∀ i, i < f i ∧ (f i).Prime ∧
      f i ≡ i.factorial-1 [MOD i.factorial] ∧
      i ≤ {z ∈ cubicArmRepresentations (f i) | z.2.2=i+2 ∧ i<z.1}.ncard := by
  have hcop (i : ℕ) : (i.factorial-1).Coprime i.factorial := by
    rw [← Nat.sub_add_cancel (Nat.factorial_pos i)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  choose f hf hp hm hg using fun i =>
    exists_prime_in_class_with_cubic_fiber_at_coefficient (Nat.factorial_pos i) (hcop i)
      (show 2 ≤ i+2 by omega) i i i
  exact ⟨f,fun i => ⟨hf i,hp i,hm i,hg i⟩⟩

end CubicDivisorFormula

section MersenneLift

private theorem exists_large_coprime_of_infinite_pairwise (S : Set ℕ)
    (hS : S.Infinite) (hpair : S.Pairwise Nat.Coprime) {w : ℕ} (hw : 0 < w) (B : ℕ) :
    ∃ x ∈ S, B < x ∧ x.Coprime w := by
  classical
  let bad := {x ∈ S | ¬x.Coprime w}
  have hfinite : bad.Finite := by
    apply ((w.primeFactors.finite_toSet).biUnion
      (t := fun p => {x ∈ S | p ∣ x}) fun p hp => ?_).subset
    · intro x hx
      obtain ⟨p,hp,hpx,hpw⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx.2
      exact Set.mem_iUnion₂.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpw,hw.ne'⟩,hx.1,hpx⟩
    · have hprime := (Nat.mem_primeFactors.mp hp).1
      apply Set.Subsingleton.finite
      rintro x ⟨hx,hpx⟩ y ⟨hy,hpy⟩
      by_contra hxy
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hpx,hpy⟩) (hpair hx hy hxy)
  obtain ⟨x,hx,hBx⟩ := (hS.sdiff hfinite).exists_gt B
  exact ⟨x,hx.1,hBx,by by_contra h; exact hx.2 ⟨hx.1,h⟩⟩

private def primePowerExponentFactor (A p j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range p, (A^(p^j))^k

private theorem primePowerExponentFactor_mul {A : ℕ} (hA : 1 < A) (p j : ℕ) :
    primePowerExponentFactor A p j * (A^(p^j)-1) = A^(p^(j+1))-1 := by
  let x := A^(p^j)
  have hx : 1 ≤ x := Nat.one_le_pow _ _ (by omega)
  have h := geom_sum_mul_add (x-1) p
  rw [Nat.sub_add_cancel hx] at h
  change (∑ k ∈ Finset.range p, x^k)*(x-1) = _
  calc
    _ = x^p-1 := by omega
    _ = A^(p^(j+1))-1 := by rw [pow_succ, pow_mul]

private theorem prime_dvd_of_dvd_two_exponent_factors {A p q i j : ℕ}
    (hA : 1 < A) (hij : i < j)
    (hqi : q ∣ primePowerExponentFactor A p i) (hqj : q ∣ primePowerExponentFactor A p j) :
    q ∣ p := by
  have hpow : q ∣ A^(p^j)-1 := by
    apply (hqi.trans ?_).trans (Nat.pow_sub_one_dvd_pow_sub_one A
      (Nat.pow_dvd_pow p (Nat.succ_le_of_lt hij)))
    rw [← primePowerExponentFactor_mul hA]
    exact dvd_mul_right _ _
  have hbase : A^(p^j) ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr hpow).symm
  have hsum : primePowerExponentFactor A p j ≡ p [MOD q] := by
    have h := Nat.ModEq.sum (s := Finset.range p) (fun k _ => hbase.pow k)
    rw [show (∑ k ∈ Finset.range p, (1:ℕ)^k)=p by simp] at h
    exact h
  exact Nat.modEq_zero_iff_dvd.mp (hsum.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqj))

private theorem prime_squared_not_dvd_exponent_factor {A p j : ℕ}
    (hA : 1 < A) (hp : p.Prime) (hj : 0 < j) :
    ¬ p^2 ∣ primePowerExponentFactor A p j := by
  intro h
  by_cases hbase : p ∣ A-1
  · obtain ⟨v,hv⟩ := hbase
    have hAv : A = p*v+1 := by omega
    have hstep : A^p ≡ 1 [MOD p^2] := by
      rw [hAv]
      have hd : p^2 ∣ (p*v)^2 := pow_dvd_pow_of_dvd (dvd_mul_right p v) 2
      have hv' := (one_add_pow_mod_square (p*v) p).of_dvd hd
      have he : 1+p*(p*v) = 1+v*p^2 := by ring
      exact hv'.trans (he ▸ modEq_add_mul_right 1 v _)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hx : A^(p^(k+1)) ≡ 1 [MOD p^2] := by
      calc
        A^(p^(k+1)) = (A^p)^(p^k) := by rw [pow_succ' p k,pow_mul]
        _ ≡ 1 [MOD p^2] := by simpa only [one_pow] using hstep.pow (p^k)
    have hsum := Nat.ModEq.sum (s := Finset.range p) (fun d _ => hx.pow d)
    rw [show (∑ d ∈ Finset.range p, (1:ℕ)^d)=p by simp] at hsum
    change primePowerExponentFactor A p (k+1) ≡ p [MOD p^2] at hsum
    have hp2 : p^2 ∣ p :=
      Nat.modEq_zero_iff_dvd.mp (hsum.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
    have hle := Nat.le_of_dvd hp.pos hp2
    have hlt : p < p*p := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    exact hlt.not_ge (by simpa only [pow_two] using hle)
  · have hd : p ∣ A^(p^(j+1))-1 := by
      rw [← primePowerExponentFactor_mul hA]
      exact ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h).trans (dvd_mul_right _ _)
    let : Fact p.Prime := ⟨hp⟩
    have hpow : A^(p^(j+1)) ≡ A [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      push_cast
      exact ZMod.pow_card_pow (A : ZMod p))
    have h1 : A^(p^(j+1)) ≡ 1 [MOD p] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr hd).symm
    exact hbase ((Nat.modEq_iff_dvd' (by omega : 1 ≤ A)).mp (hpow.symm.trans h1).symm)

private def coprimeExponentFactor (A p j : ℕ) : ℕ :=
  ordCompl[p] (primePowerExponentFactor A p (j+1))

private theorem primePowerExponentFactor_pos {A p j : ℕ} (hp : p.Prime) :
    0 < primePowerExponentFactor A p j := by
  have hmem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have h := Finset.single_le_sum (f := fun k => (A^(p^j))^k) (fun k _ => Nat.zero_le _) hmem
  change 1 ≤ ∑ k ∈ Finset.range p, (A^(p^j))^k
  rw [pow_zero] at h
  exact h

private theorem coprimeExponentFactor_pairwise {A p : ℕ} (hA : 1 < A) (hp : p.Prime) :
    Pairwise fun i j => (coprimeExponentFactor A p i).Coprime (coprimeExponentFactor A p j) := by
  suffices h : ∀ {i j : ℕ}, i < j →
      (coprimeExponentFactor A p i).Coprime (coprimeExponentFactor A p j) from
    fun i j hne => (lt_or_gt_of_ne hne).elim h fun h' => (h h').symm
  intro i j hij
  by_contra hc
  obtain ⟨q,hq,hqi,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hqp := prime_dvd_of_dvd_two_exponent_factors hA (Nat.succ_lt_succ hij)
    (hqi.trans (Nat.ordCompl_dvd _ _)) (hqj.trans (Nat.ordCompl_dvd _ _))
  have hqeq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  subst q
  exact Nat.not_dvd_ordCompl hp (primePowerExponentFactor_pos hp).ne' hqi

private theorem tendsto_coprimeExponentFactor {A p : ℕ} (hA : 1 < A) (hp : p.Prime) :
    Filter.Tendsto (coprimeExponentFactor A p) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B => ⟨p*B+1,fun j hj => ?_⟩
  let F := primePowerExponentFactor A p (j+1)
  have hmem : 1 ∈ Finset.range p := Finset.mem_range.mpr hp.one_lt
  have hsum := Finset.single_le_sum (f := fun k => (A^(p^(j+1)))^k)
    (fun k _ => Nat.zero_le _) hmem
  rw [pow_one] at hsum
  have hjp : j < p^(j+1) := (Nat.lt_succ_self j).trans_le (Nat.lt_pow_self hp.one_lt).le
  have hlarge : p*B < F := (show p*B < j by omega).trans
    (hjp.trans_le ((Nat.lt_pow_self hA).le.trans hsum))
  have hfactor : F.factorization p ≤ 1 := by
    by_contra! h
    exact prime_squared_not_dvd_exponent_factor hA hp (Nat.succ_pos j)
      ((Nat.pow_dvd_pow p h).trans (Nat.ordProj_dvd F p))
  have hProj : ordProj[p] F ≤ p := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hfactor
  change B ≤ ordCompl[p] F
  by_contra! h
  have hsmall : F ≤ p*B := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self F p]
    exact Nat.mul_le_mul hProj h.le
  exact hlarge.not_ge hsmall

private def primeExponentFactor (A p : ℕ) : ℕ := (A^p-1)/(A-1)

private theorem primeExponentFactor_mul {A : ℕ} (_hA : 1 < A) (p : ℕ) :
    (A-1)*primeExponentFactor A p = A^p-1 := by
  exact Nat.mul_div_cancel' (by simpa only [pow_one] using
    (Nat.pow_sub_one_dvd_pow_sub_one A (one_dvd p)))

/-- Unbounded exponent moduli closed under taking divisors supply arbitrarily
large divisors of powers minus one that avoid any fixed prime support. -/
theorem exists_large_coprime_power_sub_one_divisor {A : ℕ} (hA : 1 < A) (S : Set ℕ)
    (hdown : ∀ {d m : ℕ}, d ∣ m → m ∈ S → d ∈ S)
    (hS : ∀ B : ℕ, ∃ m ∈ S, B < m) {w : ℕ} (hw : 0 < w) (B : ℕ) :
    ∃ m ∈ S, 0 < m ∧ ∃ q, B < q ∧ q.Coprime w ∧ q ∣ A^m-1 := by
  classical
  let P : Set ℕ := {p | p.Prime ∧ p ∈ S}
  by_cases hP : P.Infinite
  · let T := primeExponentFactor A '' P
    have hinj : Function.Injective (primeExponentFactor A) := by
      intro p q he
      have h := (primeExponentFactor_mul hA p).symm.trans
        ((congrArg ((A-1)*·) he).trans (primeExponentFactor_mul hA q))
      have hp : 0 < A^p := pow_pos (by omega) _
      have hq : 0 < A^q := pow_pos (by omega) _
      exact Nat.pow_right_injective hA (show A^p=A^q by omega)
    have hpair : T.Pairwise Nat.Coprime := by
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hne
      have hpq : p ≠ q := fun h => hne (congrArg (primeExponentFactor A) h)
      have hgcd := (Nat.coprime_primes hp.1 hq.1).mpr hpq
      change Nat.gcd (primeExponentFactor A p) (primeExponentFactor A q)=1
      have he : (A-1)*Nat.gcd (primeExponentFactor A p) (primeExponentFactor A q)=A-1 := by
        rw [← Nat.gcd_mul_left,primeExponentFactor_mul hA,primeExponentFactor_mul hA,
          Nat.pow_sub_one_gcd_pow_sub_one,hgcd.gcd_eq_one,pow_one]
      exact Nat.eq_of_mul_eq_mul_left (show 0 < A-1 by omega) (he.trans (mul_one _).symm)
    obtain ⟨q,⟨p,hp,rfl⟩,hlt,hcop⟩ :=
      exists_large_coprime_of_infinite_pairwise T (hP.image hinj.injOn) hpair hw B
    have hd : primeExponentFactor A p ∣ A^p-1 := by
      rw [← primeExponentFactor_mul hA]
      exact dvd_mul_left _ _
    exact ⟨p,hp.2,hp.1.pos,_,hlt,hcop,hd⟩
  · by_cases hpow : ∃ p : ℕ, p.Prime ∧ ∀ j, p^j ∈ S
    · obtain ⟨p,hp,hmem⟩ := hpow
      let T := Set.range (coprimeExponentFactor A p)
      have hT : T.Infinite := by
        intro hf
        obtain ⟨M,hM⟩ := hf.bddAbove
        obtain ⟨j,hj⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_coprimeExponentFactor hA hp)) (M+1)
        exact (Nat.not_succ_le_self M) ((hj j le_rfl).trans (hM (Set.mem_range_self j)))
      have hpair : T.Pairwise Nat.Coprime := by
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
        exact coprimeExponentFactor_pairwise hA hp (fun h => hne (congrArg _ h))
      obtain ⟨_,⟨j,rfl⟩,hlt,hcop⟩ :=
        exists_large_coprime_of_infinite_pairwise T hT hpair hw B
      refine ⟨p^((j+1)+1),hmem _,pow_pos hp.pos _,_,hlt,hcop,?_⟩
      rw [← primePowerExponentFactor_mul hA]
      exact (Nat.ordCompl_dvd _ _).trans (dvd_mul_right _ _)
    · push Not at hpow
      have hbound (p : ℕ) : ∃ j, p.Prime → p^j ∉ S := by
        by_cases hp : p.Prime
        · obtain ⟨j,hj⟩ := hpow p hp
          exact ⟨j,fun _ => hj⟩
        · exact ⟨0,fun h => (hp h).elim⟩
      choose cap hcap using hbound
      let hfin := Set.not_infinite.mp hP
      let F := hfin.toFinset
      let C := ∏ p ∈ F, p^(cap p)
      have hle (m : ℕ) (hm : m ∈ S) (hm0 : 0 < m) : m ≤ C := by
        have hmF : m.primeFactors ⊆ F := by
          intro p hp
          obtain ⟨hprime,hpm,_⟩ := Nat.mem_primeFactors.mp hp
          exact hfin.mem_toFinset.mpr ⟨hprime,hdown hpm hm⟩
        have hcap' (p : ℕ) (hp : p ∈ m.primeFactors) : m.factorization p ≤ cap p := by
          by_contra! h
          have hd : p^(cap p) ∣ m := (Nat.pow_dvd_pow p h.le).trans (Nat.ordProj_dvd m p)
          exact hcap p (Nat.mem_primeFactors.mp hp).1 (hdown hd hm)
        calc
          m = ∏ p ∈ m.primeFactors, p^(m.factorization p) :=
            Nat.prod_primeFactors_pow_factorization hm0.ne'
          _ ≤ ∏ p ∈ m.primeFactors, p^(cap p) := Finset.prod_le_prod'
            (fun p hp => Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos (hcap' p hp))
          _ ≤ C := Finset.prod_le_prod_of_subset_of_one_le' hmF fun p hp _ =>
            Nat.one_le_pow _ _ (hfin.mem_toFinset.mp hp).1.pos
      obtain ⟨m,hm,hmC⟩ := hS C
      exact False.elim (hmC.not_ge (hle m hm (Nat.zero_lt_of_lt hmC)))


/-- The Mersenne-number case of the divisor extraction theorem. -/
theorem exists_large_coprime_mersenne_divisor (S : Set ℕ)
    (hdown : ∀ {d m : ℕ}, d ∣ m → m ∈ S → d ∈ S)
    (hS : ∀ B : ℕ, ∃ m ∈ S, B < m) {w : ℕ} (hw : 0 < w) (B : ℕ) :
    ∃ m ∈ S, 0 < m ∧ ∃ q, B < q ∧ q.Coprime w ∧ q ∣ 2^m-1 :=
  exists_large_coprime_power_sub_one_divisor (by decide : 1 < (2:ℕ)) S hdown hS hw B

open Filter in
/-- Eventual agreement with a positive integer on unbounded moduli coprime
to its hook width forces growth of exact counting fibers. -/
theorem tendsto_fiber_of_unbounded_eventual_positive_agreement
    {ι : Type*} {l : Filter ι} {f : ι → ℕ} {z : ℕ}
    (hz : 0 < z) (hf : Tendsto f l atTop)
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ m.Coprime (2*z-1) ∧
      ∀ᶠ i in l, f i ≡ z [MOD m]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  let D : Set ℕ := {m | ∀ᶠ i in l, f i ≡ z [MOD m]}
  have hD1 : 1 ∈ D := Filter.Eventually.of_forall (fun _ => Nat.modEq_one)
  have hDl {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) : a.lcm b ∈ D :=
    (ha.and hb).mono fun _ h => Nat.mod_lcm h.1 h.2
  have hDd {a b : ℕ} (ha : a ∣ b) (hb : b ∈ D) : a ∈ D :=
    hb.mono fun _ hb => hb.of_dvd ha
  let s : Set YoungDiagram := {μ | ∀ᶠ i in l, tailMatches μ (f i)}
  have hs : s.Infinite := by
    intro hfin
    obtain ⟨B,hB⟩ := (hfin.image subdiagramCount).bddAbove
    obtain ⟨m,hm,hm1,hone,hmem⟩ :=
      unbounded_divisor_family_period_one D (2*z-1) B (by omega) hD1 hDl hDd h
    have hd := (Nat.modEq_iff_dvd' hm1.le).mp hone.symm
    let R := integerResidueProfile (z:ℤ)
    have hR : R.value m = z%m := by
      change ((z:ℤ)%(m:ℤ)).toNat = _
      rw [← Int.natCast_mod,Int.toNat_natCast]
    obtain ⟨μ,hμ,hr⟩ := exists_matching_hook_of_integer_period R hm1 hz hd hR
    have htail : tailBase μ ≡ z [MOD subdiagramCount μ] := by
      change tailBase μ % subdiagramCount μ = R.value (subdiagramCount μ) at hr
      rw [hμ,hR] at hr
      rwa [hμ]
    have hh : μ ∈ s := hmem.mono fun _ hmod => htail.trans (hμ ▸ hmod.symm)
    exact (not_le_of_gt (hμ ▸ hm)) (hB (Set.mem_image_of_mem subdiagramCount hh))
  exact tendsto_fiber_of_eventual_tail_matches hs hf (fun _ h => h)

private theorem pow_modEq_of_exponent_modEq {a u v m q : ℕ} (ha : 1 < a)
    (hr : u ≡ v [MOD m]) (hq : q ∣ a^m-1) :
    a^u ≡ a^v [MOD q] := by
  have hbase : a^m ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr hq).symm
  have hpow (v : ℕ) : a^v ≡ a^(v%m) [MOD q] := by
    conv_lhs => rw [← Nat.mod_add_div v m, pow_add, pow_mul]
    simpa only [one_pow,mul_one] using (hbase.pow (v/m)).mul_left (a^(v%m))
  exact (hpow u).trans ((show u % m=v % m from hr) ▸ (hpow v).symm)

open Filter in
/-- A growing affine function of a power of a fixed base has growing exact fibers
if its exponents eventually agree with a fixed nonnegative exponent at
unbounded moduli and the corresponding affine value is positive. -/
theorem tendsto_fiber_of_affine_exponent_agreement
    {ι : Type*} {l : Filter ι} {e f : ι → ℕ} {a r A b c z : ℕ}
    (ha : 1 < a) (hz : 0 < z) (hz' : z+c=A*a^r+b) (hf : Tendsto f l atTop)
    (hshape : ∀ᶠ i in l, f i+c=A*a^(e i)+b)
    (hagr : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ∀ᶠ i in l, e i ≡ r [MOD m]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop := by
  let S : Set ℕ := {m | ∀ᶠ i in l, e i ≡ r [MOD m]}
  have hdown {d m : ℕ} (hd : d ∣ m) (hm : m ∈ S) : d ∈ S :=
    hm.mono fun _ h => h.of_dvd hd
  apply tendsto_fiber_of_unbounded_eventual_positive_agreement hz hf
  intro B
  obtain ⟨m,hm,_,q,hq,hcop,hdiv⟩ := exists_large_coprime_power_sub_one_divisor ha
    S hdown (fun B => let ⟨m,hB,he⟩ := hagr B; ⟨m,he,hB⟩) (by omega : 0 < 2*z-1) B
  refine ⟨q,hq,hcop,?_⟩
  filter_upwards [hm,hshape] with i he hs
  have hmod := ((pow_modEq_of_exponent_modEq ha he hdiv).mul_left A).add_right b
  rw [← hs, ← hz'] at hmod
  exact Nat.ModEq.add_right_cancel' c hmod

open Filter in
/-- The binary case of the affine exponent agreement criterion. -/
theorem tendsto_fiber_of_affine_binary_exponent_agreement
    {ι : Type*} {l : Filter ι} {e f : ι → ℕ} {r A b c z : ℕ}
    (hz : 0 < z) (hz' : z+c=A*2^r+b) (hf : Tendsto f l atTop)
    (hshape : ∀ᶠ i in l, f i+c=A*2^(e i)+b)
    (hagr : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ∀ᶠ i in l, e i ≡ r [MOD m]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = f i}) l atTop :=
  tendsto_fiber_of_affine_exponent_agreement (by decide : 1 < (2:ℕ)) hz hz' hf hshape hagr

open Filter in
/-- Unbounded exponent agreement with any fixed nonnegative integer forces
pointwise fiber growth for powers of two. -/
theorem tendsto_fiber_along_two_powers_of_unbounded_exponent_agreement
    {ι : Type*} {l : Filter ι} {e : ι → ℕ} {r : ℕ}
    (he : Tendsto e l atTop)
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ∀ᶠ i in l, e i ≡ r [MOD m]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2^(e i)}) l atTop := by
  have hpow : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B => ⟨B,fun _ hj => hj.trans (Nat.lt_pow_self (by decide)).le⟩
  exact tendsto_fiber_of_affine_binary_exponent_agreement (z := 2^r) (pow_pos (by decide) r)
    (A := 1) (b := 0) (c := 0) (by simp) (hpow.comp he) (Eventually.of_forall fun _ => by simp) h

open Filter in
/-- Each individual prime-adic exponent component, when it converges to
a nonnegative integer, suffices for growth along powers of two. -/
theorem tendsto_fiber_along_two_powers_of_local_exponent
    {ι : Type*} {l : Filter ι} {e : ι → ℕ} {p r : ℕ} (hp : 1 < p)
    (he : Tendsto e l atTop) (h : ∀ j : ℕ, ∀ᶠ i in l, e i ≡ r [MOD p^j]) :
    Tendsto (fun i => Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2^(e i)}) l atTop :=
  tendsto_fiber_along_two_powers_of_unbounded_exponent_agreement he
    fun B => ⟨p^B,Nat.lt_pow_self hp,h B⟩

open Filter in
/-- Every finite multiplicity is guaranteed throughout one sufficiently
fine exponent class around the given nonnegative integer. -/
theorem two_power_fiber_ge_on_local_exponent_class {p : ℕ} (hp : 1 < p) (r K : ℕ) :
    ∃ j N : ℕ, ∀ e ≥ N, e ≡ r [MOD p^j] →
      K ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = 2^e} := by
  by_contra! h
  choose e he hm hk using fun j => h j j
  have he' : Tendsto e atTop atTop := tendsto_atTop_atTop.mpr fun B =>
    ⟨B,fun j hj => hj.trans (he j)⟩
  have hr (j : ℕ) : ∀ᶠ i in atTop, e i ≡ r [MOD p^j] :=
    (eventually_ge_atTop j).mono fun i hi => (hm i).of_dvd (Nat.pow_dvd_pow p hi)
  have hge := tendsto_fiber_along_two_powers_of_local_exponent hp he' hr
  exact ((tendsto_atTop.mp hge K).exists).elim fun i hi => (hk i).not_ge hi

end MersenneLift

end A116473FirstRow
