import RamseyGapRepresentatives240

def ramseyRepresentatives244 : List GapRepresentative := [
  ⟨63, 152, 147, 10, 2, 12, 1⟩,
  ⟨64, 5, 14, 1, 9, 11, 0⟩,
  ⟨64, 7, 29, 2, 9, 11, 1⟩,
  ⟨64, 9, 208, 15, 3, 15, 5⟩
]

theorem ramseyRepresentatives244Valid : ramseyRepresentatives244.all GapRepresentative.valid = true := by
  decide +kernel
