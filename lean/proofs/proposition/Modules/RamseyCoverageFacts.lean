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
      decide (v.period < 66) &&
      ((ramseyIntervalsFor v.period).map CoverageInterval.rational).contains v.rational) =
      true := by
  decide +kernel

theorem ramseyCoverageExamplesRecorded (v : CoverageInterval)
    (hv : v ∈ ramseyCoverageIntervals.toList) :
    v.rational ∈ ramseyIntervals.map CoverageInterval.rational := by
  have h := List.all_eq_true.mp allExamplesRecorded v hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, hContains⟩ := h
  have hMem : v.rational ∈ (ramseyIntervalsFor v.period).map CoverageInterval.rational := by
    simpa using hContains
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hMem
  refine List.mem_map.mpr ⟨w, ?_, he⟩
  exact List.mem_flatMap.mpr ⟨v.period, List.mem_range.mpr hp, hw⟩

private theorem row9 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals9.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row10 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals10.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row11 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals11.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row12 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals12.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row13 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals13.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row14 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals14.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row15 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals15.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row16 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals16.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row17 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals17.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row18 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals18.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row19 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals19.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row20 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals20.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row21 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals21.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row22 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals22.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row23 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals23.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row24 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals24.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row25 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals25.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row26 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals26.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row27 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals27.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row28 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals28.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row29 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals29.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row30 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals30.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row31 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals31.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row32 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals32.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row33 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals33.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row34 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals34.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row35 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals35.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row36 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals36.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row37 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals37.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row38 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals38.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row39 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals39.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row40 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals40.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row41 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals41.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row42 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals42.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row43 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals43.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row44 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals44.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row45 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals45.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row46 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals46.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row47 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals47.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row48 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals48.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row49 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals49.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row50 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals50.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row51 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals51.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row52 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals52.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row53 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals53.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row54 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals54.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row55 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals55.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row56 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals56.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row57 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals57.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row58 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals58.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row59 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals59.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row60 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals60.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row61 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals61.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row62 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals62.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row63 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals63.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row64 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals64.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem row65 :
    ramseyCoverageExceptions.all (fun q => ramseyIntervals65.all
      (fun v => !v.covers q.1 q.2)) = true := by
  decide +kernel

private theorem allExceptionsUncoveredAt (p : ℕ) (hp : p < 66) :
    ramseyCoverageExceptions.all (fun q => (ramseyIntervalsFor p).all
      (fun v => !v.covers q.1 q.2)) = true := by
  by_cases hlo : 9 ≤ p
  · interval_cases p
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
    · exact row33
    · exact row34
    · exact row35
    · exact row36
    · exact row37
    · exact row38
    · exact row39
    · exact row40
    · exact row41
    · exact row42
    · exact row43
    · exact row44
    · exact row45
    · exact row46
    · exact row47
    · exact row48
    · exact row49
    · exact row50
    · exact row51
    · exact row52
    · exact row53
    · exact row54
    · exact row55
    · exact row56
    · exact row57
    · exact row58
    · exact row59
    · exact row60
    · exact row61
    · exact row62
    · exact row63
    · exact row64
    · exact row65
  · interval_cases p <;> rfl

theorem ramseyCoverageExceptionsUncovered (q : ℕ × ℕ) (hq : q ∈ ramseyCoverageExceptions)
    (v : CoverageInterval) (hv : v ∈ ramseyIntervals) : v.covers q.1 q.2 = false := by
  obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hv
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (allExceptionsUncoveredAt p (List.mem_range.mp hp)) q hq) v hvp
  cases hvb : v.covers q.1 q.2 <;> simp [hvb] at h ⊢

private theorem periodMatches :
    (List.range 66).all (fun p =>
      (ramseyIntervalsFor p).all (fun v => decide (v.period = p))) = true := by
  decide +kernel

private def periodSet (p : ℕ) : Finset (ℕ × ℕ × ℚ × ℚ) :=
  ((ramseyIntervalsFor p).map CoverageInterval.rational).toFinset

theorem ramseyIntervals_card :
    (ramseyIntervals.map CoverageInterval.rational).toFinset.card = 728 := by
  have hUnion : (ramseyIntervals.map CoverageInterval.rational).toFinset =
      (Finset.range 66).biUnion periodSet := by
    ext v
    simp only [ramseyIntervals, List.mem_toFinset, List.mem_map, List.mem_flatMap,
      Finset.mem_biUnion, Finset.mem_range, periodSet]
    constructor
    · rintro ⟨w, ⟨p, hp, hw⟩, rfl⟩
      exact ⟨p, List.mem_range.mp hp, w, hw, rfl⟩
    · rintro ⟨p, hp, w, hw, rfl⟩
      exact ⟨w, ⟨p, List.mem_range.mpr hp, hw⟩, rfl⟩
  rw [hUnion]
  have hPeriod {p v} (hp : p ∈ Finset.range 66) (hv : v ∈ periodSet p) : v.1 = p := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hlist := List.all_eq_true.mp periodMatches p
      (List.mem_range.mpr (Finset.mem_range.mp hp))
    exact of_decide_eq_true (List.all_eq_true.mp hlist w hw)
  have hDisjoint : ((Finset.range 66 : Finset ℕ) : Set ℕ).PairwiseDisjoint periodSet := by
    intro p hp q hq hpq
    exact Finset.disjoint_left.mpr (fun _ hvp hvq =>
      hpq ((hPeriod hp hvp).symm.trans (hPeriod hq hvq)))
  rw [Finset.card_biUnion hDisjoint]
  decide +kernel
