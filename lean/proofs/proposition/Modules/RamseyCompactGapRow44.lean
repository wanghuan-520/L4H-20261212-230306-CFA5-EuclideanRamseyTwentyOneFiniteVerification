import RamseyGapRepresentatives

private def compactRow44Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .byReference 60 7 16,
  .byReference 10 1 99,
  .byReference 48 5 17,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 3 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 1 3 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 3 4 0
]

private theorem compactRow44Part0Valid : compactGapChunkValid ramseyRepresentatives 44 0 compactRow44Part0 = true := by
  decide +kernel

private def compactRow44Part32 : List CompactGapCertificate := [
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .byReference 10 1 100,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 6 8 0,
  .rejected 0 1 0
]

private theorem compactRow44Part32Valid : compactGapChunkValid ramseyRepresentatives 44 32 compactRow44Part32 = true := by
  decide +kernel

private def compactRow44Part64 : List CompactGapCertificate := [
  .rejected 8 9 0,
  .byReference 129 14 101,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .byReference 48 5 102,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 1 3 1,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 0 2 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 5 6 0
]

private theorem compactRow44Part64Valid : compactGapChunkValid ramseyRepresentatives 44 64 compactRow44Part64 = true := by
  decide +kernel

private def compactRow44Part96 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 2 9 2,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 2 9 5,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 5 6 0
]

private theorem compactRow44Part96Valid : compactGapChunkValid ramseyRepresentatives 44 96 compactRow44Part96 = true := by
  decide +kernel

private def compactRow44Part128 : List CompactGapCertificate := [
  .rejected 0 2 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 1 3 0,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .byReference 48 5 102,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .byReference 129 14 101,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 4 6 0
]

private theorem compactRow44Part128Valid : compactGapChunkValid ramseyRepresentatives 44 128 compactRow44Part128 = true := by
  decide +kernel

private def compactRow44Part160 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .byReference 10 1 100,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 2 3 0
]

private theorem compactRow44Part160Valid : compactGapChunkValid ramseyRepresentatives 44 160 compactRow44Part160 = true := by
  decide +kernel

private def compactRow44Part192 : List CompactGapCertificate := [
  .rejected 1 3 1,
  .rejected 4 6 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 5 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .byReference 48 5 17,
  .byReference 10 1 99,
  .byReference 60 7 16,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 2 3 0
]

private theorem compactRow44Part192Valid : compactGapChunkValid ramseyRepresentatives 44 192 compactRow44Part192 = true := by
  decide +kernel

def ramseyCompactGapRow44 : List CompactGapCertificate :=
  compactRow44Part0 ++ compactRow44Part32 ++ compactRow44Part64 ++ compactRow44Part96 ++ compactRow44Part128 ++ compactRow44Part160 ++ compactRow44Part192

theorem ramseyCompactGapRow44Valid : compactGapRowValid ramseyRepresentatives 44 ramseyCompactGapRow44 = true := by
  unfold ramseyCompactGapRow44
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow44Part0Valid ?_
  refine compactGapChunk_append compactRow44Part32Valid ?_
  refine compactGapChunk_append compactRow44Part64Valid ?_
  refine compactGapChunk_append compactRow44Part96Valid ?_
  refine compactGapChunk_append compactRow44Part128Valid ?_
  refine compactGapChunk_append compactRow44Part160Valid ?_
  exact compactRow44Part192Valid
