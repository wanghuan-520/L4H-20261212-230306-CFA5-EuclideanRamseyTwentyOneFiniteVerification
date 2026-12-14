import RamseyCoverageData
import RamseyIntervalData

private theorem allIntervalsPositive :
    ramseyIntervals.all (fun v => decide (v.period ≠ 0 ∧ v.denominator ≠ 0)) = true := by
  decide +kernel

theorem ramseyIntervalsPositive (v : CoverageInterval) (hv : v ∈ ramseyIntervals) :
    v.period ≠ 0 ∧ v.denominator ≠ 0 :=
  of_decide_eq_true (List.all_eq_true.mp allIntervalsPositive v hv)

private theorem allExamplesPositive :
    ramseyCoverageIntervals.toList.all
      (fun v => decide (v.period ≠ 0 ∧ v.denominator ≠ 0)) = true := by
  decide +kernel

theorem ramseyCoverageExamplesPositive (v : CoverageInterval)
    (hv : v ∈ ramseyCoverageIntervals.toList) : v.period ≠ 0 ∧ v.denominator ≠ 0 :=
  of_decide_eq_true (List.all_eq_true.mp allExamplesPositive v hv)

private theorem allExamplesRecorded :
    ramseyCoverageIntervals.toList.all (fun v =>
      (ramseyIntervals.map CoverageInterval.rational).contains v.rational) = true := by
  decide +kernel

theorem ramseyCoverageExamplesRecorded (v : CoverageInterval)
    (hv : v ∈ ramseyCoverageIntervals.toList) :
    v.rational ∈ ramseyIntervals.map CoverageInterval.rational := by
  simpa using List.all_eq_true.mp allExamplesRecorded v hv

private theorem allExceptionsUncovered :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

theorem ramseyCoverageExceptionsUncovered (q : ℕ × ℕ) (hq : q ∈ ramseyCoverageExceptions)
    (v : CoverageInterval) (hv : v ∈ ramseyIntervals) : v.covers q.1 q.2 = false := by
  exact Bool.not_eq_true'.mp (List.all_eq_true.mp (List.all_eq_true.mp allExceptionsUncovered q hq) v hv)

theorem ramseyIntervals_card :
    (ramseyIntervals.map CoverageInterval.rational).toFinset.card = 728 := by
  decide +kernel
