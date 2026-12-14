import RamseyGapRepresentatives

private def compactRow32Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .byReference 114 17 42,
  .byReference 48 7 43,
  .rejected 9 11 0,
  .byReference 34 5 44,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 7 0
]

private theorem compactRow32Part0Valid : compactGapChunkValid ramseyRepresentatives 32 0 compactRow32Part0 = true := by
  decide +kernel

private def compactRow32Part32 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 1 2 0,
  .rejected 3 8 2,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0
]

private theorem compactRow32Part32Valid : compactGapChunkValid ramseyRepresentatives 32 32 compactRow32Part32 = true := by
  decide +kernel

private def compactRow32Part64 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 4 5 0,
  .rejected 0 2 1,
  .rejected 0 3 2,
  .rejected 9 10 0
]

private theorem compactRow32Part64Valid : compactGapChunkValid ramseyRepresentatives 32 64 compactRow32Part64 = true := by
  decide +kernel

private def compactRow32Part96 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 8 3,
  .rejected 1 2 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0
]

private theorem compactRow32Part96Valid : compactGapChunkValid ramseyRepresentatives 32 96 compactRow32Part96 = true := by
  decide +kernel

private def compactRow32Part128 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .byReference 34 5 44,
  .rejected 9 11 0,
  .byReference 48 7 43,
  .byReference 114 17 42,
  .rejected 9 10 0,
  .rejected 4 5 0
]

private theorem compactRow32Part128Valid : compactGapChunkValid ramseyRepresentatives 32 128 compactRow32Part128 = true := by
  decide +kernel

def ramseyCompactGapRow32 : List CompactGapCertificate :=
  compactRow32Part0 ++ compactRow32Part32 ++ compactRow32Part64 ++ compactRow32Part96 ++ compactRow32Part128

theorem ramseyCompactGapRow32Valid : compactGapRowValid ramseyRepresentatives 32 ramseyCompactGapRow32 = true := by
  unfold ramseyCompactGapRow32
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow32Part0Valid ?_
  refine compactGapChunk_append compactRow32Part32Valid ?_
  refine compactGapChunk_append compactRow32Part64Valid ?_
  refine compactGapChunk_append compactRow32Part96Valid ?_
  exact compactRow32Part128Valid
