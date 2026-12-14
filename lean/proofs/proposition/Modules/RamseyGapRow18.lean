import RamseyGapCheck

private def row18Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 4 1 0 3 1,
  .accepted 18 5 0 3 2,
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
  .accepted 4 1 0 10 2,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row18Part0Valid : gapChunkValid 18 0 row18Part0 = true := by
  decide +kernel

private def row18Part32 : List GapCertificate := [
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
  .accepted 4 1 0 10 3,
  .rejected 7 9 0,
  .rejected 0 1 0]

private theorem row18Part32Valid : gapChunkValid 18 32 row18Part32 = true := by
  decide +kernel

private def row18Part64 : List GapCertificate := [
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
  .accepted 18 5 0 3 1,
  .accepted 4 1 0 3 2,
  .rejected 8 9 0]

private theorem row18Part64Valid : gapChunkValid 18 64 row18Part64 = true := by
  decide +kernel

def ramseyGapRow18 : List GapCertificate :=
  row18Part0 ++ row18Part32 ++ row18Part64

theorem ramseyGapRow18Valid : gapRowValid 18 ramseyGapRow18 = true := by
  unfold ramseyGapRow18
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row18Part0Valid ?_
  refine gapChunk_append row18Part32Valid ?_
  exact row18Part64Valid
