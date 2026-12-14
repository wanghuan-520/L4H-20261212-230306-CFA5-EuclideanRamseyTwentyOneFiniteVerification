import RamseyGapRepresentatives236

def ramseyRepresentatives240 : List GapRepresentative := [
  ⟨63, 10, 15, 1, 9, 11, 1⟩,
  ⟨63, 11, 63, 5, 3, 10, 6⟩,
  ⟨63, 76, 15, 1, 9, 11, 0⟩,
  ⟨63, 101, 74, 5, 1, 11, 9⟩
]

theorem ramseyRepresentatives240Valid : ramseyRepresentatives240.all GapRepresentative.valid = true := by
  decide +kernel
