import RamseyGapRepresentatives4

private def certificate8 : GapRepresentative := ⟨17, 41, 4, 1, 2, 7, 4⟩

private theorem certificate8Block0 : representativeBlock certificate8 0 8 = true := by
  decide +kernel

private theorem certificate8Block8 : representativeBlock certificate8 8 4 = true := by
  decide +kernel

private theorem certificate8Block12 : representativeBlock certificate8 12 2 = true := by
  decide +kernel

private theorem certificate8Block14 : representativeBlock certificate8 14 2 = true := by
  decide +kernel

private theorem certificate8Block16 : representativeBlock certificate8 16 1 = true := by
  decide +kernel

private theorem certificate8Block17 : representativeBlock certificate8 17 1 = true := by
  decide +kernel

private theorem certificate8Block18 : representativeBlock certificate8 18 1 = true := by
  decide +kernel

private theorem certificate8Block19 : representativeBlock certificate8 19 1 = true := by
  decide +kernel

private theorem certificate8Block20 : representativeBlock certificate8 20 1 = true := by
  decide +kernel

private theorem certificate8Valid : certificate8.valid = true := by
  apply representative_valid_of_blocks certificate8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate8 0 8 13 certificate8Block0 ?_
  refine representativeBlock_append certificate8 8 4 9 certificate8Block8 ?_
  refine representativeBlock_append certificate8 12 2 7 certificate8Block12 ?_
  refine representativeBlock_append certificate8 14 2 5 certificate8Block14 ?_
  refine representativeBlock_append certificate8 16 1 4 certificate8Block16 ?_
  refine representativeBlock_append certificate8 17 1 3 certificate8Block17 ?_
  refine representativeBlock_append certificate8 18 1 2 certificate8Block18 ?_
  refine representativeBlock_append certificate8 19 1 1 certificate8Block19 ?_
  exact certificate8Block20

private def certificate9 : GapRepresentative := ⟨18, 3, 18, 5, 0, 3, 2⟩

private theorem certificate9Block0 : representativeBlock certificate9 0 8 = true := by
  decide +kernel

private theorem certificate9Block8 : representativeBlock certificate9 8 4 = true := by
  decide +kernel

private theorem certificate9Block12 : representativeBlock certificate9 12 2 = true := by
  decide +kernel

private theorem certificate9Block14 : representativeBlock certificate9 14 2 = true := by
  decide +kernel

private theorem certificate9Block16 : representativeBlock certificate9 16 1 = true := by
  decide +kernel

private theorem certificate9Block17 : representativeBlock certificate9 17 1 = true := by
  decide +kernel

private theorem certificate9Block18 : representativeBlock certificate9 18 1 = true := by
  decide +kernel

private theorem certificate9Block19 : representativeBlock certificate9 19 1 = true := by
  decide +kernel

private theorem certificate9Block20 : representativeBlock certificate9 20 1 = true := by
  decide +kernel

private theorem certificate9Valid : certificate9.valid = true := by
  apply representative_valid_of_blocks certificate9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate9 0 8 13 certificate9Block0 ?_
  refine representativeBlock_append certificate9 8 4 9 certificate9Block8 ?_
  refine representativeBlock_append certificate9 12 2 7 certificate9Block12 ?_
  refine representativeBlock_append certificate9 14 2 5 certificate9Block14 ?_
  refine representativeBlock_append certificate9 16 1 4 certificate9Block16 ?_
  refine representativeBlock_append certificate9 17 1 3 certificate9Block17 ?_
  refine representativeBlock_append certificate9 18 1 2 certificate9Block18 ?_
  refine representativeBlock_append certificate9 19 1 1 certificate9Block19 ?_
  exact certificate9Block20

private def certificate10 : GapRepresentative := ⟨18, 29, 4, 1, 0, 10, 2⟩

private theorem certificate10Block0 : representativeBlock certificate10 0 8 = true := by
  decide +kernel

private theorem certificate10Block8 : representativeBlock certificate10 8 4 = true := by
  decide +kernel

private theorem certificate10Block12 : representativeBlock certificate10 12 2 = true := by
  decide +kernel

private theorem certificate10Block14 : representativeBlock certificate10 14 2 = true := by
  decide +kernel

private theorem certificate10Block16 : representativeBlock certificate10 16 1 = true := by
  decide +kernel

private theorem certificate10Block17 : representativeBlock certificate10 17 1 = true := by
  decide +kernel

private theorem certificate10Block18 : representativeBlock certificate10 18 1 = true := by
  decide +kernel

private theorem certificate10Block19 : representativeBlock certificate10 19 1 = true := by
  decide +kernel

private theorem certificate10Block20 : representativeBlock certificate10 20 1 = true := by
  decide +kernel

private theorem certificate10Valid : certificate10.valid = true := by
  apply representative_valid_of_blocks certificate10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate10 0 8 13 certificate10Block0 ?_
  refine representativeBlock_append certificate10 8 4 9 certificate10Block8 ?_
  refine representativeBlock_append certificate10 12 2 7 certificate10Block12 ?_
  refine representativeBlock_append certificate10 14 2 5 certificate10Block14 ?_
  refine representativeBlock_append certificate10 16 1 4 certificate10Block16 ?_
  refine representativeBlock_append certificate10 17 1 3 certificate10Block17 ?_
  refine representativeBlock_append certificate10 18 1 2 certificate10Block18 ?_
  refine representativeBlock_append certificate10 19 1 1 certificate10Block19 ?_
  exact certificate10Block20

private def certificate11 : GapRepresentative := ⟨21, 2, 78, 17, 0, 17, 9⟩

private theorem certificate11Block0 : representativeBlock certificate11 0 8 = true := by
  decide +kernel

private theorem certificate11Block8 : representativeBlock certificate11 8 4 = true := by
  decide +kernel

private theorem certificate11Block12 : representativeBlock certificate11 12 2 = true := by
  decide +kernel

private theorem certificate11Block14 : representativeBlock certificate11 14 2 = true := by
  decide +kernel

private theorem certificate11Block16 : representativeBlock certificate11 16 1 = true := by
  decide +kernel

private theorem certificate11Block17 : representativeBlock certificate11 17 1 = true := by
  decide +kernel

private theorem certificate11Block18 : representativeBlock certificate11 18 1 = true := by
  decide +kernel

private theorem certificate11Block19 : representativeBlock certificate11 19 1 = true := by
  decide +kernel

private theorem certificate11Block20 : representativeBlock certificate11 20 1 = true := by
  decide +kernel

private theorem certificate11Valid : certificate11.valid = true := by
  apply representative_valid_of_blocks certificate11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate11 0 8 13 certificate11Block0 ?_
  refine representativeBlock_append certificate11 8 4 9 certificate11Block8 ?_
  refine representativeBlock_append certificate11 12 2 7 certificate11Block12 ?_
  refine representativeBlock_append certificate11 14 2 5 certificate11Block14 ?_
  refine representativeBlock_append certificate11 16 1 4 certificate11Block16 ?_
  refine representativeBlock_append certificate11 17 1 3 certificate11Block17 ?_
  refine representativeBlock_append certificate11 18 1 2 certificate11Block18 ?_
  refine representativeBlock_append certificate11 19 1 1 certificate11Block19 ?_
  exact certificate11Block20

def ramseyRepresentatives8 : List GapRepresentative := [certificate8, certificate9, certificate10, certificate11]

theorem ramseyRepresentatives8Valid : ramseyRepresentatives8.all GapRepresentative.valid = true := by
  simp only [ramseyRepresentatives8, List.all_cons, List.all_nil, certificate8Valid, certificate9Valid, certificate10Valid, certificate11Valid, Bool.and_self]
