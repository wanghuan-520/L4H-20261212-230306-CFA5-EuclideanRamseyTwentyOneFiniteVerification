import RamseyGapRepresentatives160

def ramseyRepresentatives164 : List GapRepresentative := [
  ⟨54, 62, 444, 35, 3, 10, 2⟩,
  ⟨54, 65, 171, 14, 0, 14, 1⟩,
  ⟨54, 86, 13, 1, 9, 11, 0⟩,
  ⟨55, 6, 25, 2, 9, 11, 1⟩
]

theorem ramseyRepresentatives164Valid : ramseyRepresentatives164.all GapRepresentative.valid = true := by
  decide +kernel
