import RamseyGapCheck

private def row54Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 186 17 0 17 9,
  .accepted 12 1 0 3 1,
  .accepted 57 5 1 5 3,
  .rejected 9 11 1,
  .accepted 54 5 0 3 2,
  .accepted 12 1 0 3 2,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0]

private theorem row54Part0Valid : gapChunkValid 54 0 row54Part0 = true := by
  decide +kernel

private def row54Part32 : List GapCertificate := [
  .rejected 5 7 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 2 4 1,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 5 7 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 444 35 3 10 2,
  .rejected 5 7 0]

private theorem row54Part32Valid : gapChunkValid 54 32 row54Part32 = true := by
  decide +kernel

private def row54Part64 : List GapCertificate := [
  .rejected 6 7 0,
  .accepted 171 14 0 14 1,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 6 2,
  .accepted 12 1 0 3 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .accepted 13 1 9 11 0,
  .accepted 12 1 0 10 2,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 8 1]

private theorem row54Part64Valid : gapChunkValid 54 64 row54Part64 = true := by
  decide +kernel

private def row54Part96 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 9 2,
  .rejected 5 7 1,
  .rejected 2 4 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 9 1]

private theorem row54Part96Valid : gapChunkValid 54 96 row54Part96 = true := by
  decide +kernel

private def row54Part128 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 2 12 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 2 12 4,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 2 4 1,
  .rejected 5 7 0,
  .rejected 3 9 1]

private theorem row54Part128Valid : gapChunkValid 54 128 row54Part128 = true := by
  decide +kernel

private def row54Part160 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .accepted 12 1 0 10 3,
  .accepted 13 1 9 11 1,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .accepted 12 1 0 3 2,
  .rejected 3 6 1]

private theorem row54Part160Valid : gapChunkValid 54 160 row54Part160 = true := by
  decide +kernel

private def row54Part192 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 8 10 1,
  .accepted 171 14 0 14 6,
  .rejected 6 7 0,
  .rejected 5 7 1,
  .accepted 444 35 3 10 5,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 5 7 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 9 10 0]

private theorem row54Part192Valid : gapChunkValid 54 192 row54Part192 = true := by
  decide +kernel

private def row54Part224 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 2 4 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 9 11 1,
  .rejected 9 10 0]

private theorem row54Part224Valid : gapChunkValid 54 224 row54Part224 = true := by
  decide +kernel

private def row54Part256 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .accepted 12 1 0 3 1,
  .accepted 54 5 0 3 1,
  .rejected 9 11 0,
  .accepted 57 5 1 5 3,
  .accepted 12 1 0 3 2,
  .accepted 186 17 0 17 8,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row54Part256Valid : gapChunkValid 54 256 row54Part256 = true := by
  decide +kernel

def ramseyGapRow54 : List GapCertificate :=
  row54Part0 ++ row54Part32 ++ row54Part64 ++ row54Part96 ++ row54Part128 ++ row54Part160 ++ row54Part192 ++ row54Part224 ++ row54Part256

theorem ramseyGapRow54Valid : gapRowValid 54 ramseyGapRow54 = true := by
  unfold ramseyGapRow54
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row54Part0Valid ?_
  refine gapChunk_append row54Part32Valid ?_
  refine gapChunk_append row54Part64Valid ?_
  refine gapChunk_append row54Part96Valid ?_
  refine gapChunk_append row54Part128Valid ?_
  refine gapChunk_append row54Part160Valid ?_
  refine gapChunk_append row54Part192Valid ?_
  refine gapChunk_append row54Part224Valid ?_
  exact row54Part256Valid
