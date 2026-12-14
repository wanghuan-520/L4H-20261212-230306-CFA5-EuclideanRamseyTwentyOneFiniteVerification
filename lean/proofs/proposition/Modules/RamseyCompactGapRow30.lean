import RamseyGapRepresentatives

private def compactRow30Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .byReference 32 5 38,
  .byReference 6 1 9,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 6 8 1
]

private theorem compactRow30Part0Valid : compactGapChunkValid ramseyRepresentatives 30 0 compactRow30Part0 = true := by
  decide +kernel

private def compactRow30Part32 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 3 6 2,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 2 1,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 11 3,
  .rejected 9 10 0
]

private theorem compactRow30Part32Valid : compactGapChunkValid ramseyRepresentatives 30 32 compactRow30Part32 = true := by
  decide +kernel

private def compactRow30Part64 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 11 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 4 5 0
]

private theorem compactRow30Part64Valid : compactGapChunkValid ramseyRepresentatives 30 64 compactRow30Part64 = true := by
  decide +kernel

private def compactRow30Part96 : List CompactGapCertificate := [
  .rejected 6 8 1,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 6 1,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0
]

private theorem compactRow30Part96Valid : compactGapChunkValid ramseyRepresentatives 30 96 compactRow30Part96 = true := by
  decide +kernel

private def compactRow30Part128 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 1 3 1,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 8 10 1,
  .byReference 6 1 9,
  .byReference 32 5 38,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 5 6 0
]

private theorem compactRow30Part128Valid : compactGapChunkValid ramseyRepresentatives 30 128 compactRow30Part128 = true := by
  decide +kernel

def ramseyCompactGapRow30 : List CompactGapCertificate :=
  compactRow30Part0 ++ compactRow30Part32 ++ compactRow30Part64 ++ compactRow30Part96 ++ compactRow30Part128

theorem ramseyCompactGapRow30Valid : compactGapRowValid ramseyRepresentatives 30 ramseyCompactGapRow30 = true := by
  unfold ramseyCompactGapRow30
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow30Part0Valid ?_
  refine compactGapChunk_append compactRow30Part32Valid ?_
  refine compactGapChunk_append compactRow30Part64Valid ?_
  refine compactGapChunk_append compactRow30Part96Valid ?_
  exact compactRow30Part128Valid
