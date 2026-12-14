import RamseyGapCheck

private def row46Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 9 1 5 7 1,
  .accepted 21 2 9 11 1,
  .accepted 97 10 1 5 3,
  .rejected 9 11 1,
  .accepted 406 45 0 18 17,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 1 8 5,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 3 4 0]

private theorem row46Part0Valid : gapChunkValid 46 0 row46Part0 = true := by
  decide +kernel

private def row46Part32 : List GapCertificate := [
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 10 2,
  .rejected 5 7 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 2 4 1,
  .rejected 2 4 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row46Part32Valid : gapChunkValid 46 32 row46Part32 = true := by
  decide +kernel

private def row46Part64 : List GapCertificate := [
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .accepted 48 5 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 52 5 0 5 2,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 7 9 1,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 3 1]

private theorem row46Part64Valid : gapChunkValid 46 64 row46Part64 = true := by
  decide +kernel

private def row46Part96 : List GapCertificate := [
  .rejected 0 2 1,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .accepted 107 10 2 12 1,
  .accepted 54 5 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .accepted 54 5 9 11 1,
  .accepted 107 10 2 12 4,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0]

private theorem row46Part96Valid : gapChunkValid 46 96 row46Part96 = true := by
  decide +kernel

private def row46Part128 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 7 9 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .accepted 52 5 0 5 3,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 9 11 0]

private theorem row46Part128Valid : gapChunkValid 46 128 row46Part128 = true := by
  decide +kernel

private def row46Part160 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 48 5 8 9 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 2 4 1,
  .rejected 2 4 0,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 5 7 1,
  .rejected 3 10 5,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 6 7 0]

private theorem row46Part160Valid : gapChunkValid 46 160 row46Part160 = true := by
  decide +kernel

private def row46Part192 : List GapCertificate := [
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 1 8 2,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 406 45 0 18 10,
  .rejected 9 11 0]

private theorem row46Part192Valid : gapChunkValid 46 192 row46Part192 = true := by
  decide +kernel

private def row46Part224 : List GapCertificate := [
  .accepted 97 10 1 5 3,
  .accepted 21 2 9 11 0,
  .accepted 9 1 5 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 1 2 0]

private theorem row46Part224Valid : gapChunkValid 46 224 row46Part224 = true := by
  decide +kernel

def ramseyGapRow46 : List GapCertificate :=
  row46Part0 ++ row46Part32 ++ row46Part64 ++ row46Part96 ++ row46Part128 ++ row46Part160 ++ row46Part192 ++ row46Part224

theorem ramseyGapRow46Valid : gapRowValid 46 ramseyGapRow46 = true := by
  unfold ramseyGapRow46
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row46Part0Valid ?_
  refine gapChunk_append row46Part32Valid ?_
  refine gapChunk_append row46Part64Valid ?_
  refine gapChunk_append row46Part96Valid ?_
  refine gapChunk_append row46Part128Valid ?_
  refine gapChunk_append row46Part160Valid ?_
  refine gapChunk_append row46Part192Valid ?_
  exact row46Part224Valid
