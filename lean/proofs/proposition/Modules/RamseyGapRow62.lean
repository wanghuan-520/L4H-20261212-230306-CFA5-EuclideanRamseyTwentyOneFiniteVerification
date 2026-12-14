import RamseyGapCheck

private def row62Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 27 2 9 11 1,
  .accepted 240 17 0 17 9,
  .accepted 14 1 6 8 1,
  .accepted 131 10 1 5 3,
  .accepted 68 5 9 11 1,
  .accepted 14 1 9 11 1,
  .accepted 602 45 0 18 17,
  .accepted 1274 85 1 18 16,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 2 0]

private theorem row62Part0Valid : gapChunkValid 62 0 row62Part0 = true := by
  decide +kernel

private def row62Part32 : List GapCertificate := [
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 3 5 1,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 3 5 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0]

private theorem row62Part32Valid : gapChunkValid 62 32 row62Part32 = true := by
  decide +kernel

private def row62Part64 : List GapCertificate := [
  .rejected 0 3 2,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 502 35 3 10 2,
  .rejected 4 13 5,
  .accepted 74 5 6 7 0,
  .rejected 2 3 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 0 6 4,
  .accepted 72 5 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1]

private theorem row62Part64Valid : gapChunkValid 62 64 row62Part64 = true := by
  decide +kernel

private def row62Part96 : List GapCertificate := [
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .accepted 208 15 1 13 7,
  .accepted 68 5 0 10 9,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0]

private theorem row62Part96Valid : gapChunkValid 62 96 row62Part96 = true := by
  decide +kernel

private def row62Part128 : List GapCertificate := [
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .accepted 15 1 9 11 0,
  .accepted 72 5 9 11 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 72 5 9 11 1]

private theorem row62Part128Valid : gapChunkValid 62 128 row62Part128 = true := by
  decide +kernel

private def row62Part160 : List GapCertificate := [
  .accepted 15 1 9 11 1,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row62Part160Valid : gapChunkValid 62 160 row62Part160 = true := by
  decide +kernel

private def row62Part192 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 68 5 0 10 6,
  .accepted 208 15 1 13 11,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .accepted 72 5 8 9 0,
  .rejected 0 6 5,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 3 4 0,
  .rejected 7 9 1]

private theorem row62Part192Valid : gapChunkValid 62 192 row62Part192 = true := by
  decide +kernel

private def row62Part224 : List GapCertificate := [
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 7 9 0,
  .rejected 9 11 1,
  .rejected 2 3 0,
  .accepted 74 5 6 7 0,
  .rejected 4 13 4,
  .accepted 502 35 3 10 5,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 0 3 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 3 5 1]

private theorem row62Part224Valid : gapChunkValid 62 224 row62Part224 = true := by
  decide +kernel

private def row62Part256 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 3 5 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 9 10 0]

private theorem row62Part256Valid : gapChunkValid 62 256 row62Part256 = true := by
  decide +kernel

private def row62Part288 : List GapCertificate := [
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 1274 85 1 18 1,
  .accepted 602 45 0 18 10,
  .accepted 14 1 9 11 0,
  .accepted 68 5 9 11 0,
  .accepted 131 10 1 5 3,
  .accepted 14 1 6 8 0,
  .accepted 240 17 0 17 8,
  .accepted 27 2 9 11 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row62Part288Valid : gapChunkValid 62 288 row62Part288 = true := by
  decide +kernel

def ramseyGapRow62 : List GapCertificate :=
  row62Part0 ++ row62Part32 ++ row62Part64 ++ row62Part96 ++ row62Part128 ++ row62Part160 ++ row62Part192 ++ row62Part224 ++ row62Part256 ++ row62Part288

theorem ramseyGapRow62Valid : gapRowValid 62 ramseyGapRow62 = true := by
  unfold ramseyGapRow62
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row62Part0Valid ?_
  refine gapChunk_append row62Part32Valid ?_
  refine gapChunk_append row62Part64Valid ?_
  refine gapChunk_append row62Part96Valid ?_
  refine gapChunk_append row62Part128Valid ?_
  refine gapChunk_append row62Part160Valid ?_
  refine gapChunk_append row62Part192Valid ?_
  refine gapChunk_append row62Part224Valid ?_
  refine gapChunk_append row62Part256Valid ?_
  exact row62Part288Valid
