import RamseyGapRepresentatives104

def ramseyRepresentatives108 : List GapRepresentative := [
  ⟨45, 54, 153, 14, 0, 14, 1⟩,
  ⟨46, 5, 21, 2, 9, 11, 1⟩,
  ⟨46, 74, 52, 5, 0, 5, 2⟩,
  ⟨46, 111, 107, 10, 2, 12, 1⟩
]

theorem ramseyRepresentatives108Valid : ramseyRepresentatives108.all GapRepresentative.valid = true := by
  decide +kernel
