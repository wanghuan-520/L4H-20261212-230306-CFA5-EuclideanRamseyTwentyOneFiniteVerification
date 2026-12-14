import RamseyGapRepresentatives

private def compactRow18Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .byReference 4 1 0,
  .byReference 18 5 9,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .byReference 4 1 10,
  .rejected 0 1 0,
  .rejected 9 10 0
]

private theorem compactRow18Part0Valid : compactGapChunkValid ramseyRepresentatives 18 0 compactRow18Part0 = true := by
  decide +kernel

private def compactRow18Part32 : List CompactGapCertificate := [
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 2 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 9 2,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 3 9 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .byReference 4 1 10,
  .rejected 7 9 0,
  .rejected 0 1 0
]

private theorem compactRow18Part32Valid : compactGapChunkValid ramseyRepresentatives 18 32 compactRow18Part32 = true := by
  decide +kernel

private def compactRow18Part64 : List CompactGapCertificate := [
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .byReference 18 5 9,
  .byReference 4 1 0,
  .rejected 8 9 0
]

private theorem compactRow18Part64Valid : compactGapChunkValid ramseyRepresentatives 18 64 compactRow18Part64 = true := by
  decide +kernel

def ramseyCompactGapRow18 : List CompactGapCertificate :=
  compactRow18Part0 ++ compactRow18Part32 ++ compactRow18Part64

theorem ramseyCompactGapRow18Valid : compactGapRowValid ramseyRepresentatives 18 ramseyCompactGapRow18 = true := by
  unfold ramseyCompactGapRow18
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow18Part0Valid ?_
  refine compactGapChunk_append compactRow18Part32Valid ?_
  exact compactRow18Part64Valid
