import RamseyGapRepresentatives148

def ramseyRepresentatives152 : List GapRepresentative := [
  ⟨53, 9, 157, 15, 1, 7, 4⟩,
  ⟨53, 10, 195, 17, 1, 18, 16⟩,
  ⟨53, 20, 13, 1, 9, 10, 0⟩,
  ⟨53, 61, 442, 35, 3, 10, 2⟩
]

theorem ramseyRepresentatives152Valid : ramseyRepresentatives152.all GapRepresentative.valid = true := by
  decide +kernel
