import RamseyGapRepresentatives20

def ramseyRepresentatives24 : List GapRepresentative := [
  ⟨25, 3, 41, 7, 1, 15, 6⟩,
  ⟨25, 4, 29, 5, 9, 11, 1⟩,
  ⟨25, 37, 27, 5, 8, 9, 0⟩,
  ⟨25, 40, 6, 1, 0, 10, 9⟩
]

theorem ramseyRepresentatives24Valid : ramseyRepresentatives24.all GapRepresentative.valid = true := by
  decide +kernel
