import RamseyGapCheck

private def row32Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .accepted 114 17 0 17 9,
  .accepted 48 7 1 15 6,
  .rejected 9 11 0,
  .accepted 34 5 8 9 0,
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
  .rejected 6 7 0]

private theorem row32Part0Valid : gapChunkValid 32 0 row32Part0 = true := by
  decide +kernel

private def row32Part32 : List GapCertificate := [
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
  .rejected 4 5 0]

private theorem row32Part32Valid : gapChunkValid 32 32 row32Part32 = true := by
  decide +kernel

private def row32Part64 : List GapCertificate := [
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
  .rejected 9 10 0]

private theorem row32Part64Valid : gapChunkValid 32 64 row32Part64 = true := by
  decide +kernel

private def row32Part96 : List GapCertificate := [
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
  .rejected 0 1 0]

private theorem row32Part96Valid : gapChunkValid 32 96 row32Part96 = true := by
  decide +kernel

private def row32Part128 : List GapCertificate := [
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
  .accepted 34 5 8 9 0,
  .rejected 9 11 0,
  .accepted 48 7 1 15 1,
  .accepted 114 17 0 17 8,
  .rejected 9 10 0,
  .rejected 4 5 0]

private theorem row32Part128Valid : gapChunkValid 32 128 row32Part128 = true := by
  decide +kernel

def ramseyGapRow32 : List GapCertificate :=
  row32Part0 ++ row32Part32 ++ row32Part64 ++ row32Part96 ++ row32Part128

theorem ramseyGapRow32Valid : gapRowValid 32 ramseyGapRow32 = true := by
  unfold ramseyGapRow32
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row32Part0Valid ?_
  refine gapChunk_append row32Part32Valid ?_
  refine gapChunk_append row32Part64Valid ?_
  refine gapChunk_append row32Part96Valid ?_
  exact row32Part128Valid
