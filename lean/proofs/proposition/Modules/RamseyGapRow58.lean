import RamseyGapCheck

private def row58Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 23 2 5 7 1,
  .accepted 14 1 5 7 1,
  .accepted 94 7 1 15 6,
  .accepted 64 5 7 9 1,
  .rejected 9 11 1,
  .accepted 34 3 1 7 4,
  .accepted 1092 85 1 18 16,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .accepted 14 1 8 9 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 0 3 2,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 9 0,
  .rejected 4 5 0]

private theorem row58Part0Valid : gapChunkValid 58 0 row58Part0 = true := by
  decide +kernel

private def row58Part32 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 1 8 5,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 2 4 1,
  .rejected 6 8 1,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 4 7 2,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 9 10 0]

private theorem row58Part32Valid : gapChunkValid 58 32 row58Part32 = true := by
  decide +kernel

private def row58Part64 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 2 9 2,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .accepted 14 1 9 11 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 6 2,
  .accepted 66 5 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 8 10 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 68 5 1 11 9,
  .rejected 9 10 0,
  .rejected 8 9 0]

private theorem row58Part64Valid : gapChunkValid 58 64 row58Part64 = true := by
  decide +kernel

private def row58Part96 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 1 2 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .accepted 202 15 3 9 2,
  .rejected 7 11 3,
  .rejected 0 2 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 5 7 0]

private theorem row58Part96Valid : gapChunkValid 58 96 row58Part96 = true := by
  decide +kernel

private def row58Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .accepted 67 5 2 12 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .accepted 67 5 2 12 4,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0]

private theorem row58Part128Valid : gapChunkValid 58 128 row58Part128 = true := by
  decide +kernel

private def row58Part160 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 7 11 3,
  .accepted 202 15 3 9 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 1 2 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 9 0]

private theorem row58Part160Valid : gapChunkValid 58 160 row58Part160 = true := by
  decide +kernel

private def row58Part192 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 68 5 1 11 6,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .accepted 66 5 8 9 0,
  .rejected 3 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 8 10 1,
  .accepted 14 1 9 11 1,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 2 9 5]

private theorem row58Part192Valid : gapChunkValid 58 192 row58Part192 = true := by
  decide +kernel

private def row58Part224 : List GapCertificate := [
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 4 7 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 6 8 0,
  .rejected 2 4 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 8 10 1]

private theorem row58Part224Valid : gapChunkValid 58 224 row58Part224 = true := by
  decide +kernel

private def row58Part256 : List GapCertificate := [
  .rejected 1 8 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 0 3 1,
  .rejected 0 2 1,
  .rejected 9 11 0,
  .accepted 14 1 8 9 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 8 10 0,
  .accepted 1092 85 1 18 1,
  .accepted 34 3 1 7 5,
  .rejected 9 11 0,
  .accepted 64 5 7 9 0,
  .accepted 94 7 1 15 1,
  .accepted 14 1 5 7 0,
  .accepted 23 2 5 7 0,
  .rejected 9 11 1,
  .rejected 8 9 0]

private theorem row58Part256Valid : gapChunkValid 58 256 row58Part256 = true := by
  decide +kernel

private def row58Part288 : List GapCertificate := [
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row58Part288Valid : gapChunkValid 58 288 row58Part288 = true := by
  decide +kernel

def ramseyGapRow58 : List GapCertificate :=
  row58Part0 ++ row58Part32 ++ row58Part64 ++ row58Part96 ++ row58Part128 ++ row58Part160 ++ row58Part192 ++ row58Part224 ++ row58Part256 ++ row58Part288

theorem ramseyGapRow58Valid : gapRowValid 58 ramseyGapRow58 = true := by
  unfold ramseyGapRow58
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row58Part0Valid ?_
  refine gapChunk_append row58Part32Valid ?_
  refine gapChunk_append row58Part64Valid ?_
  refine gapChunk_append row58Part96Valid ?_
  refine gapChunk_append row58Part128Valid ?_
  refine gapChunk_append row58Part160Valid ?_
  refine gapChunk_append row58Part192Valid ?_
  refine gapChunk_append row58Part224Valid ?_
  refine gapChunk_append row58Part256Valid ?_
  exact row58Part288Valid
