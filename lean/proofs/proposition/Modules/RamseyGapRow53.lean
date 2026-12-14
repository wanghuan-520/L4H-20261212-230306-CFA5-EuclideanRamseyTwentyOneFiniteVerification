import RamseyGapCheck

private def row53Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .accepted 13 1 9 11 0,
  .accepted 192 17 0 17 9,
  .accepted 12 1 6 8 1,
  .accepted 56 5 7 9 1,
  .rejected 9 11 1,
  .accepted 157 15 1 7 4,
  .accepted 195 17 1 18 16,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .accepted 13 1 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 1 8 5]

private theorem row53Part0Valid : gapChunkValid 53 0 row53Part0 = true := by
  decide +kernel

private def row53Part32 : List GapCertificate := [
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 3 5 0,
  .rejected 1 2 0,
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
  .rejected 9 11 0,
  .accepted 442 35 3 10 2,
  .rejected 5 7 0,
  .rejected 0 1 0]

private theorem row53Part32Valid : gapChunkValid 53 32 row53Part32 = true := by
  decide +kernel

private def row53Part64 : List GapCertificate := [
  .accepted 13 1 9 11 0,
  .rejected 7 9 1,
  .rejected 0 2 0,
  .rejected 4 6 1,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .accepted 87 7 2 16 6,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 2 4 0,
  .accepted 62 5 1 11 9,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0]

private theorem row53Part64Valid : gapChunkValid 53 64 row53Part64 = true := by
  decide +kernel

private def row53Part96 : List GapCertificate := [
  .rejected 1 2 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 0 2 1,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 9 2,
  .rejected 5 7 1,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .accepted 839 65 1 14 5]

private theorem row53Part96Valid : gapChunkValid 53 96 row53Part96 = true := by
  decide +kernel

private def row53Part128 : List GapCertificate := [
  .accepted 121 10 2 12 1,
  .accepted 63 5 9 11 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 63 5 9 11 1,
  .accepted 121 10 2 12 4,
  .accepted 839 65 1 14 8,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 5 7 0,
  .rejected 3 9 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0]

private theorem row53Part128Valid : gapChunkValid 53 128 row53Part128 = true := by
  decide +kernel

private def row53Part160 : List GapCertificate := [
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 1 2 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 62 5 1 11 6,
  .rejected 2 4 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 87 7 2 16 1,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 4 5 0,
  .rejected 7 9 1]

private theorem row53Part160Valid : gapChunkValid 53 160 row53Part160 = true := by
  decide +kernel

private def row53Part192 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 0 2 0,
  .rejected 7 9 0,
  .accepted 13 1 9 11 1,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .accepted 442 35 3 10 5,
  .rejected 9 11 1,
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
  .rejected 1 2 0,
  .rejected 3 5 1,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 2 4 0]

private theorem row53Part192Valid : gapChunkValid 53 192 row53Part192 = true := by
  decide +kernel

private def row53Part224 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 1 8 2,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 6 8 1,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .accepted 13 1 9 10 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 8 10 0,
  .accepted 195 17 1 18 1]

private theorem row53Part224Valid : gapChunkValid 53 224 row53Part224 = true := by
  decide +kernel

private def row53Part256 : List GapCertificate := [
  .accepted 157 15 1 7 5,
  .rejected 9 11 0,
  .accepted 56 5 7 9 0,
  .accepted 12 1 6 8 0,
  .accepted 192 17 0 17 8,
  .accepted 13 1 9 11 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row53Part256Valid : gapChunkValid 53 256 row53Part256 = true := by
  decide +kernel

def ramseyGapRow53 : List GapCertificate :=
  row53Part0 ++ row53Part32 ++ row53Part64 ++ row53Part96 ++ row53Part128 ++ row53Part160 ++ row53Part192 ++ row53Part224 ++ row53Part256

theorem ramseyGapRow53Valid : gapRowValid 53 ramseyGapRow53 = true := by
  unfold ramseyGapRow53
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row53Part0Valid ?_
  refine gapChunk_append row53Part32Valid ?_
  refine gapChunk_append row53Part64Valid ?_
  refine gapChunk_append row53Part96Valid ?_
  refine gapChunk_append row53Part128Valid ?_
  refine gapChunk_append row53Part160Valid ?_
  refine gapChunk_append row53Part192Valid ?_
  refine gapChunk_append row53Part224Valid ?_
  exact row53Part256Valid
