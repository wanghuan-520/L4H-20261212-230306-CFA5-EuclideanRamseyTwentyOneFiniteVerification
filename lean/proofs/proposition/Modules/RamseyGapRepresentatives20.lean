import RamseyGapRepresentatives16

def ramseyRepresentatives20 : List GapRepresentative := [
  ⟨23, 4, 203, 45, 0, 18, 17⟩,
  ⟨23, 34, 24, 5, 8, 9, 0⟩,
  ⟨24, 2, 5, 1, 0, 6, 2⟩,
  ⟨25, 2, 11, 2, 9, 11, 1⟩
]

theorem ramseyRepresentatives20Valid : ramseyRepresentatives20.all GapRepresentative.valid = true := by
  decide +kernel
