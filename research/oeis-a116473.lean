import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Set.Card

/-! Adding cells to the first row of a Young diagram. -/

namespace A116473FirstRow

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

end A116473FirstRow
