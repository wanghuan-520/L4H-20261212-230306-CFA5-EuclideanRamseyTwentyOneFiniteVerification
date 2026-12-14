import RamseyGapRepresentatives252

def ramseyRepresentatives256 : List GapRepresentative := [
  ⟨65, 9, 72, 5, 7, 9, 1⟩,
  ⟨65, 11, 193, 15, 1, 7, 4⟩,
  ⟨65, 12, 73, 5, 8, 9, 0⟩,
  ⟨65, 74, 79, 5, 9, 11, 0⟩
]

theorem ramseyRepresentatives256Valid : ramseyRepresentatives256.all GapRepresentative.valid = true := by
  decide +kernel
