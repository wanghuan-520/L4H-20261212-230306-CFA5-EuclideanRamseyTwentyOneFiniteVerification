import RamseyGapRepresentatives40

def ramseyRepresentatives44 : List GapRepresentative := [
  ⟨32, 6, 34, 5, 8, 9, 0⟩,
  ⟨33, 4, 53, 7, 1, 15, 6⟩,
  ⟨33, 6, 39, 5, 8, 9, 0⟩,
  ⟨33, 38, 276, 35, 3, 10, 2⟩
]

theorem ramseyRepresentatives44Valid : ramseyRepresentatives44.all GapRepresentative.valid = true := by
  decide +kernel
