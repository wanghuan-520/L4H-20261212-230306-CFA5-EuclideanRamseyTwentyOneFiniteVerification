import RamseyGapRepresentatives256

private def certificate260 : GapRepresentative := ⟨65, 75, 110, 7, 3, 10, 2⟩

private theorem certificate260Block0 : representativeBlock certificate260 0 8 = true := by
  decide +kernel

private theorem certificate260Block8 : representativeBlock certificate260 8 4 = true := by
  decide +kernel

private theorem certificate260Block12 : representativeBlock certificate260 12 2 = true := by
  decide +kernel

private theorem certificate260Block14 : representativeBlock certificate260 14 2 = true := by
  decide +kernel

private theorem certificate260Block16 : representativeBlock certificate260 16 1 = true := by
  decide +kernel

private theorem certificate260Block17 : representativeBlock certificate260 17 1 = true := by
  decide +kernel

private theorem certificate260Block18 : representativeBlock certificate260 18 1 = true := by
  decide +kernel

private theorem certificate260Block19 : representativeBlock certificate260 19 1 = true := by
  decide +kernel

private theorem certificate260Block20 : representativeBlock certificate260 20 1 = true := by
  decide +kernel

private theorem certificate260Valid : certificate260.valid = true := by
  apply representative_valid_of_blocks certificate260 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate260 0 8 13 certificate260Block0 ?_
  refine representativeBlock_append certificate260 8 4 9 certificate260Block8 ?_
  refine representativeBlock_append certificate260 12 2 7 certificate260Block12 ?_
  refine representativeBlock_append certificate260 14 2 5 certificate260Block14 ?_
  refine representativeBlock_append certificate260 16 1 4 certificate260Block16 ?_
  refine representativeBlock_append certificate260 17 1 3 certificate260Block17 ?_
  refine representativeBlock_append certificate260 18 1 2 certificate260Block18 ?_
  refine representativeBlock_append certificate260 19 1 1 certificate260Block19 ?_
  exact certificate260Block20

private def certificate261 : GapRepresentative := ⟨65, 96, 96, 7, 1, 15, 8⟩

private theorem certificate261Block0 : representativeBlock certificate261 0 8 = true := by
  decide +kernel

private theorem certificate261Block8 : representativeBlock certificate261 8 4 = true := by
  decide +kernel

private theorem certificate261Block12 : representativeBlock certificate261 12 2 = true := by
  decide +kernel

private theorem certificate261Block14 : representativeBlock certificate261 14 2 = true := by
  decide +kernel

private theorem certificate261Block16 : representativeBlock certificate261 16 1 = true := by
  decide +kernel

private theorem certificate261Block17 : representativeBlock certificate261 17 1 = true := by
  decide +kernel

private theorem certificate261Block18 : representativeBlock certificate261 18 1 = true := by
  decide +kernel

private theorem certificate261Block19 : representativeBlock certificate261 19 1 = true := by
  decide +kernel

private theorem certificate261Block20 : representativeBlock certificate261 20 1 = true := by
  decide +kernel

private theorem certificate261Valid : certificate261.valid = true := by
  apply representative_valid_of_blocks certificate261 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate261 0 8 13 certificate261Block0 ?_
  refine representativeBlock_append certificate261 8 4 9 certificate261Block8 ?_
  refine representativeBlock_append certificate261 12 2 7 certificate261Block12 ?_
  refine representativeBlock_append certificate261 14 2 5 certificate261Block14 ?_
  refine representativeBlock_append certificate261 16 1 4 certificate261Block16 ?_
  refine representativeBlock_append certificate261 17 1 3 certificate261Block17 ?_
  refine representativeBlock_append certificate261 18 1 2 certificate261Block18 ?_
  refine representativeBlock_append certificate261 19 1 1 certificate261Block19 ?_
  exact certificate261Block20

private def certificate262 : GapRepresentative := ⟨65, 157, 74, 5, 2, 12, 1⟩

private theorem certificate262Block0 : representativeBlock certificate262 0 8 = true := by
  decide +kernel

private theorem certificate262Block8 : representativeBlock certificate262 8 4 = true := by
  decide +kernel

private theorem certificate262Block12 : representativeBlock certificate262 12 2 = true := by
  decide +kernel

private theorem certificate262Block14 : representativeBlock certificate262 14 2 = true := by
  decide +kernel

private theorem certificate262Block16 : representativeBlock certificate262 16 1 = true := by
  decide +kernel

private theorem certificate262Block17 : representativeBlock certificate262 17 1 = true := by
  decide +kernel

private theorem certificate262Block18 : representativeBlock certificate262 18 1 = true := by
  decide +kernel

private theorem certificate262Block19 : representativeBlock certificate262 19 1 = true := by
  decide +kernel

private theorem certificate262Block20 : representativeBlock certificate262 20 1 = true := by
  decide +kernel

private theorem certificate262Valid : certificate262.valid = true := by
  apply representative_valid_of_blocks certificate262 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate262 0 8 13 certificate262Block0 ?_
  refine representativeBlock_append certificate262 8 4 9 certificate262Block8 ?_
  refine representativeBlock_append certificate262 12 2 7 certificate262Block12 ?_
  refine representativeBlock_append certificate262 14 2 5 certificate262Block14 ?_
  refine representativeBlock_append certificate262 16 1 4 certificate262Block16 ?_
  refine representativeBlock_append certificate262 17 1 3 certificate262Block17 ?_
  refine representativeBlock_append certificate262 18 1 2 certificate262Block18 ?_
  refine representativeBlock_append certificate262 19 1 1 certificate262Block19 ?_
  exact certificate262Block20

def ramseyRepresentatives260 : List GapRepresentative := [certificate260, certificate261, certificate262]

theorem ramseyRepresentatives260Valid : ramseyRepresentatives260.all GapRepresentative.valid = true := by
  simp only [ramseyRepresentatives260, List.all_cons, List.all_nil, certificate260Valid, certificate261Valid, certificate262Valid, Bool.and_self]
