import RamseyGapRepresentatives88

def ramseyRepresentatives92 : List GapRepresentative := [
  ⟨42, 67, 48, 5, 1, 13, 7⟩,
  ⟨43, 4, 150, 17, 0, 17, 9⟩,
  ⟨43, 5, 10, 1, 6, 8, 1⟩,
  ⟨43, 6, 142, 15, 3, 15, 5⟩
]

theorem ramseyRepresentatives92Valid : ramseyRepresentatives92.all GapRepresentative.valid = true := by
  decide +kernel
