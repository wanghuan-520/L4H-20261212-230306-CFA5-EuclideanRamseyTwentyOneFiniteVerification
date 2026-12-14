import RamseyCompactGapCheck

private def certificate0 : GapRepresentative := ⟨9, 1, 2, 1, 0, 3, 1⟩

private theorem certificate0Block0 : representativeBlock certificate0 0 8 = true := by
  decide +kernel

private theorem certificate0Block8 : representativeBlock certificate0 8 4 = true := by
  decide +kernel

private theorem certificate0Block12 : representativeBlock certificate0 12 2 = true := by
  decide +kernel

private theorem certificate0Block14 : representativeBlock certificate0 14 2 = true := by
  decide +kernel

private theorem certificate0Block16 : representativeBlock certificate0 16 1 = true := by
  decide +kernel

private theorem certificate0Block17 : representativeBlock certificate0 17 1 = true := by
  decide +kernel

private theorem certificate0Block18 : representativeBlock certificate0 18 1 = true := by
  decide +kernel

private theorem certificate0Block19 : representativeBlock certificate0 19 1 = true := by
  decide +kernel

private theorem certificate0Block20 : representativeBlock certificate0 20 1 = true := by
  decide +kernel

private theorem certificate0Valid : certificate0.valid = true := by
  apply representative_valid_of_blocks certificate0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate0 0 8 13 certificate0Block0 ?_
  refine representativeBlock_append certificate0 8 4 9 certificate0Block8 ?_
  refine representativeBlock_append certificate0 12 2 7 certificate0Block12 ?_
  refine representativeBlock_append certificate0 14 2 5 certificate0Block14 ?_
  refine representativeBlock_append certificate0 16 1 4 certificate0Block16 ?_
  refine representativeBlock_append certificate0 17 1 3 certificate0Block17 ?_
  refine representativeBlock_append certificate0 18 1 2 certificate0Block18 ?_
  refine representativeBlock_append certificate0 19 1 1 certificate0Block19 ?_
  exact certificate0Block20

private def certificate1 : GapRepresentative := ⟨13, 1, 3, 1, 9, 11, 0⟩

private theorem certificate1Block0 : representativeBlock certificate1 0 8 = true := by
  decide +kernel

private theorem certificate1Block8 : representativeBlock certificate1 8 4 = true := by
  decide +kernel

private theorem certificate1Block12 : representativeBlock certificate1 12 2 = true := by
  decide +kernel

private theorem certificate1Block14 : representativeBlock certificate1 14 2 = true := by
  decide +kernel

private theorem certificate1Block16 : representativeBlock certificate1 16 1 = true := by
  decide +kernel

private theorem certificate1Block17 : representativeBlock certificate1 17 1 = true := by
  decide +kernel

private theorem certificate1Block18 : representativeBlock certificate1 18 1 = true := by
  decide +kernel

private theorem certificate1Block19 : representativeBlock certificate1 19 1 = true := by
  decide +kernel

private theorem certificate1Block20 : representativeBlock certificate1 20 1 = true := by
  decide +kernel

private theorem certificate1Valid : certificate1.valid = true := by
  apply representative_valid_of_blocks certificate1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate1 0 8 13 certificate1Block0 ?_
  refine representativeBlock_append certificate1 8 4 9 certificate1Block8 ?_
  refine representativeBlock_append certificate1 12 2 7 certificate1Block12 ?_
  refine representativeBlock_append certificate1 14 2 5 certificate1Block14 ?_
  refine representativeBlock_append certificate1 16 1 4 certificate1Block16 ?_
  refine representativeBlock_append certificate1 17 1 3 certificate1Block17 ?_
  refine representativeBlock_append certificate1 18 1 2 certificate1Block18 ?_
  refine representativeBlock_append certificate1 19 1 1 certificate1Block19 ?_
  exact certificate1Block20

private def certificate2 : GapRepresentative := ⟨13, 5, 3, 1, 0, 1, 0⟩

private theorem certificate2Block0 : representativeBlock certificate2 0 8 = true := by
  decide +kernel

private theorem certificate2Block8 : representativeBlock certificate2 8 4 = true := by
  decide +kernel

private theorem certificate2Block12 : representativeBlock certificate2 12 2 = true := by
  decide +kernel

private theorem certificate2Block14 : representativeBlock certificate2 14 2 = true := by
  decide +kernel

private theorem certificate2Block16 : representativeBlock certificate2 16 1 = true := by
  decide +kernel

private theorem certificate2Block17 : representativeBlock certificate2 17 1 = true := by
  decide +kernel

private theorem certificate2Block18 : representativeBlock certificate2 18 1 = true := by
  decide +kernel

private theorem certificate2Block19 : representativeBlock certificate2 19 1 = true := by
  decide +kernel

private theorem certificate2Block20 : representativeBlock certificate2 20 1 = true := by
  decide +kernel

private theorem certificate2Valid : certificate2.valid = true := by
  apply representative_valid_of_blocks certificate2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate2 0 8 13 certificate2Block0 ?_
  refine representativeBlock_append certificate2 8 4 9 certificate2Block8 ?_
  refine representativeBlock_append certificate2 12 2 7 certificate2Block12 ?_
  refine representativeBlock_append certificate2 14 2 5 certificate2Block14 ?_
  refine representativeBlock_append certificate2 16 1 4 certificate2Block16 ?_
  refine representativeBlock_append certificate2 17 1 3 certificate2Block17 ?_
  refine representativeBlock_append certificate2 18 1 2 certificate2Block18 ?_
  refine representativeBlock_append certificate2 19 1 1 certificate2Block19 ?_
  exact certificate2Block20

private def certificate3 : GapRepresentative := ⟨13, 21, 14, 5, 7, 8, 0⟩

private theorem certificate3Block0 : representativeBlock certificate3 0 8 = true := by
  decide +kernel

private theorem certificate3Block8 : representativeBlock certificate3 8 4 = true := by
  decide +kernel

private theorem certificate3Block12 : representativeBlock certificate3 12 2 = true := by
  decide +kernel

private theorem certificate3Block14 : representativeBlock certificate3 14 2 = true := by
  decide +kernel

private theorem certificate3Block16 : representativeBlock certificate3 16 1 = true := by
  decide +kernel

private theorem certificate3Block17 : representativeBlock certificate3 17 1 = true := by
  decide +kernel

private theorem certificate3Block18 : representativeBlock certificate3 18 1 = true := by
  decide +kernel

private theorem certificate3Block19 : representativeBlock certificate3 19 1 = true := by
  decide +kernel

private theorem certificate3Block20 : representativeBlock certificate3 20 1 = true := by
  decide +kernel

private theorem certificate3Valid : certificate3.valid = true := by
  apply representative_valid_of_blocks certificate3 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine representativeBlock_append certificate3 0 8 13 certificate3Block0 ?_
  refine representativeBlock_append certificate3 8 4 9 certificate3Block8 ?_
  refine representativeBlock_append certificate3 12 2 7 certificate3Block12 ?_
  refine representativeBlock_append certificate3 14 2 5 certificate3Block14 ?_
  refine representativeBlock_append certificate3 16 1 4 certificate3Block16 ?_
  refine representativeBlock_append certificate3 17 1 3 certificate3Block17 ?_
  refine representativeBlock_append certificate3 18 1 2 certificate3Block18 ?_
  refine representativeBlock_append certificate3 19 1 1 certificate3Block19 ?_
  exact certificate3Block20

def ramseyRepresentatives0 : List GapRepresentative := [certificate0, certificate1, certificate2, certificate3]

theorem ramseyRepresentatives0Valid : ramseyRepresentatives0.all GapRepresentative.valid = true := by
  simp only [ramseyRepresentatives0, List.all_cons, List.all_nil, certificate0Valid, certificate1Valid, certificate2Valid, certificate3Valid, Bool.and_self]
