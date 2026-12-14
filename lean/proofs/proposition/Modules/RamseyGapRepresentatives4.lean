import RamseyGapRepresentatives0

private def certificate4 : GapRepresentative := ⟨14, 2, 3, 1, 9, 11, 0⟩

private theorem certificate4Block0 : representativeBlock certificate4 0 8 = true := by
  decide +kernel

private theorem certificate4Block8 : representativeBlock certificate4 8 4 = true := by
  decide +kernel

private theorem certificate4Block12 : representativeBlock certificate4 12 2 = true := by
  decide +kernel

private theorem certificate4Block14 : representativeBlock certificate4 14 2 = true := by
  decide +kernel

private theorem certificate4Block16 : representativeBlock certificate4 16 1 = true := by
  decide +kernel

private theorem certificate4Block17 : representativeBlock certificate4 17 1 = true := by
  decide +kernel

private theorem certificate4Block18 : representativeBlock certificate4 18 1 = true := by
  decide +kernel

private theorem certificate4Block19 : representativeBlock certificate4 19 1 = true := by
  decide +kernel

private theorem certificate4Block20 : representativeBlock certificate4 20 1 = true := by
  decide +kernel

private theorem certificate4Valid : certificate4.valid = true := by
  apply representative_valid_of_blocks certificate4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate4 0 8 13 certificate4Block0 ?_
  refine representativeBlock_append certificate4 8 4 9 certificate4Block8 ?_
  refine representativeBlock_append certificate4 12 2 7 certificate4Block12 ?_
  refine representativeBlock_append certificate4 14 2 5 certificate4Block14 ?_
  refine representativeBlock_append certificate4 16 1 4 certificate4Block16 ?_
  refine representativeBlock_append certificate4 17 1 3 certificate4Block17 ?_
  refine representativeBlock_append certificate4 18 1 2 certificate4Block18 ?_
  refine representativeBlock_append certificate4 19 1 1 certificate4Block19 ?_
  exact certificate4Block20

private def certificate5 : GapRepresentative := ⟨17, 2, 4, 1, 6, 8, 1⟩

private theorem certificate5Block0 : representativeBlock certificate5 0 8 = true := by
  decide +kernel

private theorem certificate5Block8 : representativeBlock certificate5 8 4 = true := by
  decide +kernel

private theorem certificate5Block12 : representativeBlock certificate5 12 2 = true := by
  decide +kernel

private theorem certificate5Block14 : representativeBlock certificate5 14 2 = true := by
  decide +kernel

private theorem certificate5Block16 : representativeBlock certificate5 16 1 = true := by
  decide +kernel

private theorem certificate5Block17 : representativeBlock certificate5 17 1 = true := by
  decide +kernel

private theorem certificate5Block18 : representativeBlock certificate5 18 1 = true := by
  decide +kernel

private theorem certificate5Block19 : representativeBlock certificate5 19 1 = true := by
  decide +kernel

private theorem certificate5Block20 : representativeBlock certificate5 20 1 = true := by
  decide +kernel

private theorem certificate5Valid : certificate5.valid = true := by
  apply representative_valid_of_blocks certificate5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate5 0 8 13 certificate5Block0 ?_
  refine representativeBlock_append certificate5 8 4 9 certificate5Block8 ?_
  refine representativeBlock_append certificate5 12 2 7 certificate5Block12 ?_
  refine representativeBlock_append certificate5 14 2 5 certificate5Block14 ?_
  refine representativeBlock_append certificate5 16 1 4 certificate5Block16 ?_
  refine representativeBlock_append certificate5 17 1 3 certificate5Block17 ?_
  refine representativeBlock_append certificate5 18 1 2 certificate5Block18 ?_
  refine representativeBlock_append certificate5 19 1 1 certificate5Block19 ?_
  exact certificate5Block20

private def certificate6 : GapRepresentative := ⟨17, 3, 161, 45, 0, 18, 17⟩

private theorem certificate6Block0 : representativeBlock certificate6 0 8 = true := by
  decide +kernel

private theorem certificate6Block8 : representativeBlock certificate6 8 4 = true := by
  decide +kernel

private theorem certificate6Block12 : representativeBlock certificate6 12 2 = true := by
  decide +kernel

private theorem certificate6Block14 : representativeBlock certificate6 14 2 = true := by
  decide +kernel

private theorem certificate6Block16 : representativeBlock certificate6 16 1 = true := by
  decide +kernel

private theorem certificate6Block17 : representativeBlock certificate6 17 1 = true := by
  decide +kernel

private theorem certificate6Block18 : representativeBlock certificate6 18 1 = true := by
  decide +kernel

private theorem certificate6Block19 : representativeBlock certificate6 19 1 = true := by
  decide +kernel

private theorem certificate6Block20 : representativeBlock certificate6 20 1 = true := by
  decide +kernel

private theorem certificate6Valid : certificate6.valid = true := by
  apply representative_valid_of_blocks certificate6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate6 0 8 13 certificate6Block0 ?_
  refine representativeBlock_append certificate6 8 4 9 certificate6Block8 ?_
  refine representativeBlock_append certificate6 12 2 7 certificate6Block12 ?_
  refine representativeBlock_append certificate6 14 2 5 certificate6Block14 ?_
  refine representativeBlock_append certificate6 16 1 4 certificate6Block16 ?_
  refine representativeBlock_append certificate6 17 1 3 certificate6Block17 ?_
  refine representativeBlock_append certificate6 18 1 2 certificate6Block18 ?_
  refine representativeBlock_append certificate6 19 1 1 certificate6Block19 ?_
  exact certificate6Block20

private def certificate7 : GapRepresentative := ⟨17, 20, 4, 1, 0, 1, 0⟩

private theorem certificate7Block0 : representativeBlock certificate7 0 8 = true := by
  decide +kernel

private theorem certificate7Block8 : representativeBlock certificate7 8 4 = true := by
  decide +kernel

private theorem certificate7Block12 : representativeBlock certificate7 12 2 = true := by
  decide +kernel

private theorem certificate7Block14 : representativeBlock certificate7 14 2 = true := by
  decide +kernel

private theorem certificate7Block16 : representativeBlock certificate7 16 1 = true := by
  decide +kernel

private theorem certificate7Block17 : representativeBlock certificate7 17 1 = true := by
  decide +kernel

private theorem certificate7Block18 : representativeBlock certificate7 18 1 = true := by
  decide +kernel

private theorem certificate7Block19 : representativeBlock certificate7 19 1 = true := by
  decide +kernel

private theorem certificate7Block20 : representativeBlock certificate7 20 1 = true := by
  decide +kernel

private theorem certificate7Valid : certificate7.valid = true := by
  apply representative_valid_of_blocks certificate7 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate7 0 8 13 certificate7Block0 ?_
  refine representativeBlock_append certificate7 8 4 9 certificate7Block8 ?_
  refine representativeBlock_append certificate7 12 2 7 certificate7Block12 ?_
  refine representativeBlock_append certificate7 14 2 5 certificate7Block14 ?_
  refine representativeBlock_append certificate7 16 1 4 certificate7Block16 ?_
  refine representativeBlock_append certificate7 17 1 3 certificate7Block17 ?_
  refine representativeBlock_append certificate7 18 1 2 certificate7Block18 ?_
  refine representativeBlock_append certificate7 19 1 1 certificate7Block19 ?_
  exact certificate7Block20

def ramseyRepresentatives4 : List GapRepresentative := [certificate4, certificate5, certificate6, certificate7]

theorem ramseyRepresentatives4Valid : ramseyRepresentatives4.all GapRepresentative.valid = true := by
  simp only [ramseyRepresentatives4, List.all_cons, List.all_nil, certificate4Valid, certificate5Valid, certificate6Valid, certificate7Valid, Bool.and_self]
