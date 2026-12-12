-- trureturing-ref: 9727317fd18c7ece01b4a6bc69a8a0af4bf2581d
import Target
import D5.S1.Recurrence.Partitions.HalvingPartitionProfile

open D5.S1.Recurrence.Partitions.HalvingPartitionNonregularity
open Polynomial

private theorem halvingChain_iff (n : ℕ) (parts : List ℕ) :
    IsHalvingChain n parts ↔ (∀ x ∈ parts, 0 < x) ∧ Follows n parts := by
  induction parts generalizing n with
  | nil => simp [IsHalvingChain, Follows]
  | cons p ps ih =>
    simp only [IsHalvingChain, Follows, IsHalf, ih, List.forall_mem_cons]
    tauto

private def halvingListEquiv (n : ℕ) :
    {p : List ℕ // IsHalvingChain n p ∧ p.sum = n} ≃ SourceLists n :=
  Equiv.subtypeEquivRight fun p => by
    rw [halvingChain_iff]
    tauto

private theorem halvingCount_agrees (n : ℕ) : halvingCount n = count n :=
  Nat.card_congr (halvingListEquiv n)

private theorem halvingCountLen_agrees (n l : ℕ) :
    halvingCountLen n l = lengthCount n l := by
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : List ℕ => IsHalvingChain n p ∧ p.sum = n) (fun p => p.length = l)
  let reorder := Equiv.subtypeEquivRight
    (fun p : List ℕ => show
      (IsHalvingChain n p ∧ p.sum = n ∧ p.length = l) ↔
      ((IsHalvingChain n p ∧ p.sum = n) ∧ p.length = l) from and_assoc.symm)
  exact Nat.card_congr
    (reorder.trans (flatten.symm.trans ((halvingListEquiv n).subtypeEquiv (fun _ => Iff.rfl))))

private theorem lengthPolynomial_coeff (n l : ℕ) :
    (lengthPolynomial n).coeff l = lengthCount n l := by
  classical
  rw [lengthPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, eq_comm (a := l)]
  rw [Finset.sum_boole, lengthCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast

private def thresholdCandidates (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter (fun r => 2 ^ r + r + 1 ≤ m)

private def thresholdCandidateEquiv (m : ℕ) :
    Threshold m ≃ ↥(thresholdCandidates m) where
  toFun r := ⟨r.val.val, by
    simp only [thresholdCandidates, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨r.prop.1, by omega⟩, r.prop.2⟩⟩
  invFun r := ⟨⟨r.val, by
    have hr := Finset.mem_Icc.mp (Finset.mem_filter.mp r.prop).1
    omega⟩, (Finset.mem_Icc.mp (Finset.mem_filter.mp r.prop).1).1,
    (Finset.mem_filter.mp r.prop).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  classical
  let e := thresholdCandidateEquiv m
  have hcard : thresholdCount m = Rm m :=
    (Fintype.card_congr e).trans (Fintype.card_coe _)
  have hinterval : thresholdCandidates m = Finset.Icc 1 (Rm m) := by
    ext r
    have hr := threshold_iff_le_count m r
    rw [hcard] at hr
    simp only [thresholdCandidates, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hpos, _⟩, hthreshold⟩
      exact hr.mp ⟨hpos, hthreshold⟩
    · intro h
      obtain ⟨hpos, hthreshold⟩ := hr.mpr h
      have hpow : 0 < (2 : ℕ) ^ r := by positivity
      exact ⟨⟨hpos, by omega⟩, hthreshold⟩
  have htail : (∑ r : Threshold m, (X : Polynomial ℕ) ^ (m - r.val.val)) =
      ∑ r ∈ Finset.Icc 1 (Rm m), X ^ (m - r) := by
    calc
      _ = ∑ r : ↥(thresholdCandidates m), (X : Polynomial ℕ) ^ (m - r.val) :=
        e.sum_comp (fun r => X ^ (m - r.val))
      _ = ∑ r ∈ thresholdCandidates m, (X : Polynomial ℕ) ^ (m - r) :=
        Finset.sum_coe_sort _ (fun r => X ^ (m - r))
      _ = _ := by rw [hinterval]
  constructor
  · intro l
    rw [halvingCountLen_agrees, ← lengthPolynomial_coeff, lengthPolynomial_dyadic m hm, htail]
  · rw [halvingCount_agrees, dyadic_source_count m hm]
    exact congrArg (3 + ·) hcard
