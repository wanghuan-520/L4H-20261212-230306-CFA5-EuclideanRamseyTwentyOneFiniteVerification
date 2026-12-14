import RamseyGapRepresentatives8

def ramseyRepresentatives12 : List GapRepresentative := [
  ⟨21, 4, 403, 85, 1, 18, 16⟩,
  ⟨21, 8, 5, 1, 8, 9, 0⟩,
  ⟨21, 24, 24, 5, 0, 5, 1⟩,
  ⟨21, 31, 9, 2, 0, 10, 8⟩
]

theorem ramseyRepresentatives12Valid : ramseyRepresentatives12.all GapRepresentative.valid = true := by
  decide +kernel
