import RamseyGapRepresentatives24

def ramseyRepresentatives28 : List GapRepresentative := [
  ⟨26, 3, 6, 1, 6, 8, 1⟩,
  ⟨27, 5, 6, 1, 0, 3, 2⟩,
  ⟨27, 40, 6, 1, 0, 3, 1⟩,
  ⟨29, 3, 7, 1, 5, 7, 1⟩
]

theorem ramseyRepresentatives28Valid : ramseyRepresentatives28.all GapRepresentative.valid = true := by
  decide +kernel
