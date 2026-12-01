import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Adding cells to the first row of a Young diagram. -/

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

/-- Count by the possible first-row widths, including the empty first row. -/
theorem subdiagramCount_prependRow_sum (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    subdiagramCount (prependRow w μ hw) =
      ∑ k ∈ Finset.range (w + 1), subdiagramCount (capWidth k μ) := by
  let capSub (k : Fin (w + 1)) := Set.Iic (capWidth k.val μ)
  let (k : Fin (w + 1)) : Finite (capSub k) := (subdiagrams_finite _).to_subtype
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
  let equiv : Set.Iic (prependRow w μ hw) ≃ Σ k, capSub k :=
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

/-! A finite certificate that two nonempty tails suffice to cover every residue class. -/

private structure Family where
  rows : List ℕ
  width : ℕ
  base : ℕ
  step : ℕ
  deriving DecidableEq

private def Family.Valid (threshold : ℕ) (f : Family) : Prop :=
  f.rows.headD 0 ≤ f.width ∧ f.rows.length + 1 < f.width ∧
  countRows (f.rows.headD 0) f.rows = f.step ∧
  countRows f.width (f.width :: f.rows) = f.base ∧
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
    rw [← hd, subdiagramCount_fromRows_cons, hf.2.2.2.1]
  have hb : f.base ≤ n := hf.2.2.2.2.trans hn
  have hmod : f.base ≡ n [MOD f.step] :=
    (beq_iff_eq.mp hm : n % f.step = f.base % f.step).symm
  have hdvd := (Nat.modEq_iff_dvd' hb).mp hmod
  unfold Family.diagram
  rw [subdiagramCount_prependRow_add _ hw, hbase, subdiagramCount_fromRows, hf.2.2.1,
    Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hb]

private theorem Family.diagram_wide {n threshold : ℕ} {f : Family} (hf : f.Valid threshold) :
    (f.diagram n hf).colLen 0 < (f.diagram n hf).rowLen 0 := by
  unfold Family.diagram
  rw [rowLen_prependRow]
  exact (colLen_prependRow_fromRows f.rows _).trans_lt
    (hf.2.1.trans_le (Nat.le_add_right _ _))

@[simp] theorem subdiagramCount_transpose (μ : YoungDiagram) :
    subdiagramCount μ.transpose = subdiagramCount μ := by
  unfold subdiagramCount
  apply Set.ncard_congr'
  refine
    { toFun := fun ν => ⟨ν.1.transpose, ?_⟩
      invFun := fun ν => ⟨ν.1.transpose, YoungDiagram.transpose_mono ν.2⟩
      left_inv := fun ν => Subtype.ext ν.1.transpose_transpose
      right_inv := fun ν => Subtype.ext ν.1.transpose_transpose }
  have hν := YoungDiagram.transpose_mono (Set.mem_Iic.mp ν.2)
  simpa only [Set.mem_Iic, YoungDiagram.transpose_transpose] using hν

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

/-- A node either has enough matches or splits its congruence class into finer classes. -/
private def checkCover (families : List Family) (target : ℕ) (factor : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, m, r => decide (target ≤ (matchAt families m r).length)
  | fuel + 1, m, r =>
    decide (target ≤ (matchAt families m r).length) ||
      let d := factor m r
      decide (0 < d) && (List.range d).all (fun j =>
        checkCover families target factor fuel (m * d) (r + m * j))

private theorem checkCover_sound (families : List Family) (target : ℕ) (factor : ℕ → ℕ → ℕ)
    (n fuel m : ℕ) (hm : 0 < m) (h : checkCover families target factor fuel m (n % m) = true) :
    target ≤ (families.filter (·.matches n)).length := by
  induction fuel generalizing m with
  | zero => exact (of_decide_eq_true h).trans (matchAt_le families m n)
  | succ fuel ih =>
    simp only [checkCover, Bool.or_eq_true, Bool.and_eq_true] at h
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

end A116473FirstRow
