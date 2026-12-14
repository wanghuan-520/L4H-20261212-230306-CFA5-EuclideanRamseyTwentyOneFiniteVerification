import RamseyGapRepresentatives232

def ramseyRepresentatives236 : List GapRepresentative := [
  ⟨62, 150, 15, 1, 9, 11, 0⟩,
  ⟨62, 151, 72, 5, 9, 11, 0⟩,
  ⟨63, 5, 14, 1, 2, 9, 3⟩,
  ⟨63, 8, 267, 20, 1, 5, 3⟩
]

theorem ramseyRepresentatives236Valid : ramseyRepresentatives236.all GapRepresentative.valid = true := by
  decide +kernel
