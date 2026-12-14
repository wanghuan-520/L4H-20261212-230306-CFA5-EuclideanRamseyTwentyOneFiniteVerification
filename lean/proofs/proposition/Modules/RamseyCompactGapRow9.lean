import RamseyGapRepresentatives

private def compactRow9Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .byReference 2 1 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 0
]

private theorem compactRow9Part0Valid : compactGapChunkValid ramseyRepresentatives 9 0 compactRow9Part0 = true := by
  decide +kernel

private def compactRow9Part32 : List CompactGapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .byReference 2 1 0
]

private theorem compactRow9Part32Valid : compactGapChunkValid ramseyRepresentatives 9 32 compactRow9Part32 = true := by
  decide +kernel

def ramseyCompactGapRow9 : List CompactGapCertificate :=
  compactRow9Part0 ++ compactRow9Part32

theorem ramseyCompactGapRow9Valid : compactGapRowValid ramseyRepresentatives 9 ramseyCompactGapRow9 = true := by
  unfold ramseyCompactGapRow9
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow9Part0Valid ?_
  exact compactRow9Part32Valid
