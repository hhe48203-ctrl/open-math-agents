import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq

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

private def Family.Valid (f : Family) : Prop :=
  f.rows.headD 0 ≤ f.width ∧ f.rows.length + 1 < f.width ∧
  countRows (f.rows.headD 0) f.rows = f.step ∧
  countRows f.width (f.width :: f.rows) = f.base ∧
  f.base ≤ 2480 ∧ f.step ∣ 3960

private instance (f : Family) : Decidable f.Valid := by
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
    (seed :: certificate).all (fun f => decide f.Valid) = true := by decide +kernel

private theorem certificate_valid {f : Family} (hf : f ∈ seed :: certificate) : f.Valid := by
  have h := List.all_eq_true.mp certificate_valid_check f hf
  exact of_decide_eq_true h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem certificate_distinct :
    ((seed :: certificate).map (fun f => (fromRows f.rows).cells)).Nodup := by decide +kernel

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
      rw [Family.matches, Family.matches,
        Nat.mod_mod_of_dvd _ (certificate_valid (List.mem_cons_of_mem _ hf)).2.2.2.2.2]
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

private def selected (n : ℕ) : List Family := seed :: certificate.filter (·.matches n)

private theorem selected_sublist (n : ℕ) : List.Sublist (selected n) (seed :: certificate) :=
  List.filter_sublist.cons_cons _

private theorem selected_matches {n : ℕ} {f : Family} (hf : f ∈ selected n) : f.matches n = true := by
  rcases List.mem_cons.mp hf with rfl | hf
  · simp [Family.matches, seed, Nat.mod_one]
  · exact (List.mem_filter.mp hf).2

private def Family.diagram (n : ℕ) (f : Family) (hf : f.Valid) : YoungDiagram :=
  prependRow (f.width + (n - f.base) / f.step) (fromRows f.rows)
    ((rowLen_fromRows _).le.trans (hf.1.trans (Nat.le_add_right _ _)))

private theorem Family.diagram_count {n : ℕ} {f : Family} (hf : f.Valid) (hn : 2480 ≤ n)
    (hm : f.matches n = true) : subdiagramCount (f.diagram n hf) = n := by
  have hw : (fromRows f.rows).rowLen 0 ≤ f.width := (rowLen_fromRows _).le.trans hf.1
  have hbase : subdiagramCount (prependRow f.width (fromRows f.rows) hw) = f.base := by
    have hd : fromRows (f.width :: f.rows) = prependRow f.width (fromRows f.rows) hw := by
      change prependRow f.width (capWidth f.width (fromRows f.rows)) _ = _
      congr 1
      exact capWidth_eq_self hw
    rw [← hd, subdiagramCount_fromRows_cons, hf.2.2.2.1]
  have hb : f.base ≤ n := hf.2.2.2.2.1.trans hn
  have hmod : f.base ≡ n [MOD f.step] :=
    (beq_iff_eq.mp hm : n % f.step = f.base % f.step).symm
  have hdvd := (Nat.modEq_iff_dvd' hb).mp hmod
  unfold Family.diagram
  rw [subdiagramCount_prependRow_add _ hw, hbase, subdiagramCount_fromRows, hf.2.2.1,
    Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hb]

private theorem Family.diagram_wide {n : ℕ} {f : Family} (hf : f.Valid) :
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

/-- Every `n ≥ 2480` is the subdiagram count of at least six different Young diagrams. -/
theorem six_le_subdiagramCount_fiber {n : ℕ} (hn : 2480 ≤ n) :
    6 ≤ Set.ncard {μ : YoungDiagram | subdiagramCount μ = n} := by
  let choices : Set Family := {f | f ∈ selected n}
  let : Finite {μ : YoungDiagram | subdiagramCount μ = n} :=
    (subdiagramCount_fiber_finite n).to_subtype
  let valid (f : choices) := certificate_valid ((selected_sublist n).subset f.2)
  let wide (f : choices) := f.1.diagram n (valid f)
  let emit (p : Bool × choices) : {μ : YoungDiagram | subdiagramCount μ = n} :=
    ⟨if p.1 then (wide p.2).transpose else wide p.2, by
      have h := Family.diagram_count (valid p.2) hn (selected_matches p.2.2)
      cases p.1 <;> simpa [wide] using h⟩
  have hwide (f : choices) : (wide f).colLen 0 < (wide f).rowLen 0 :=
    Family.diagram_wide (valid f)
  have hinj : Function.Injective wide := by
    intro f g h
    apply Subtype.ext
    apply List.inj_on_of_nodup_map certificate_distinct
      ((selected_sublist n).subset f.2) ((selected_sublist n).subset g.2)
    simpa [wide, Family.diagram] using
      congrArg (fun μ => (dropFirstRow μ).cells) h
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
  have hlist : (selected n).Nodup := (selected_sublist n).nodup
    (certificate_distinct.of_map (fun f => (fromRows f.rows).cells))
  have hchoices : Nat.card choices = (selected n).length := by
    have hs : choices = ((selected n).toFinset : Set Family) := by ext f; simp [choices]
    rw [Nat.card_coe_set_eq, hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup hlist]
  have hcard := Nat.card_le_card_of_injective emit hem
  rw [Nat.card_prod, hchoices, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_coe_set_eq] at hcard
  have hcov := coverage n
  simp only [selected, List.length_cons] at hcard
  omega

end A116473FirstRow
