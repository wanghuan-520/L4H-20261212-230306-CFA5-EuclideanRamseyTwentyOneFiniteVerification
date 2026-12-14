import RamseyGapCheck

private def row31Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 0 17 9,
  .accepted 131 20 1 5 3,
  .accepted 7 1 9 11 1,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 2 4 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 4 6 0,
  .rejected 2 4 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0]

private theorem row31Part0Valid : gapChunkValid 31 0 row31Part0 = true := by
  decide +kernel

private def row31Part32 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .accepted 34 5 0 10 9,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 8 10 1,
  .rejected 2 3 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row31Part32Valid : gapChunkValid 31 32 row31Part32 = true := by
  decide +kernel

private def row31Part64 : List GapCertificate := [
  .rejected 0 3 1,
  .rejected 4 6 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 2 3 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 2 3 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 4 6 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 0 3 2,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0]

private theorem row31Part64Valid : gapChunkValid 31 64 row31Part64 = true := by
  decide +kernel

private def row31Part96 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 2 3 0,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .accepted 34 5 0 10 6,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 2 1,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 0,
  .rejected 1 2 0]

private theorem row31Part96Valid : gapChunkValid 31 96 row31Part96 = true := by
  decide +kernel

private def row31Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 4 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 2 4 1,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 10 1,
  .accepted 7 1 9 11 0,
  .accepted 131 20 1 5 3,
  .rejected 0 17 8,
  .rejected 9 10 0,
  .rejected 5 6 0]

private theorem row31Part128Valid : gapChunkValid 31 128 row31Part128 = true := by
  decide +kernel

def ramseyGapRow31 : List GapCertificate :=
  row31Part0 ++ row31Part32 ++ row31Part64 ++ row31Part96 ++ row31Part128

theorem ramseyGapRow31Valid : gapRowValid 31 ramseyGapRow31 = true := by
  unfold ramseyGapRow31
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row31Part0Valid ?_
  refine gapChunk_append row31Part32Valid ?_
  refine gapChunk_append row31Part64Valid ?_
  refine gapChunk_append row31Part96Valid ?_
  exact row31Part128Valid
