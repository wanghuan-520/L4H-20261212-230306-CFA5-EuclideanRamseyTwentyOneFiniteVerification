import RamseyGapCheck

private def row49Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 21 2 9 11 1,
  .accepted 12 1 0 7 2,
  .accepted 11 1 0 10 4,
  .accepted 21 2 9 11 0,
  .accepted 53 5 9 11 1,
  .accepted 56 5 8 9 0,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 6 8 0,
  .rejected 4 6 1,
  .rejected 1 3 0]

private theorem row49Part0Valid : gapChunkValid 49 0 row49Part0 = true := by
  decide +kernel

private def row49Part32 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 2 4 1,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 2 5 2,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .accepted 56 5 0 5 1,
  .rejected 4 15 2,
  .rejected 6 7 0,
  .accepted 11 1 0 5 2,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 4 6 1,
  .rejected 5 7 1]

private theorem row49Part32Valid : gapChunkValid 49 32 row49Part32 = true := by
  decide +kernel

private def row49Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 12 1 3 8 2,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .accepted 12 1 9 11 0,
  .accepted 54 5 0 7 5,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 9 10 0]

private theorem row49Part64Valid : gapChunkValid 49 64 row49Part64 = true := by
  decide +kernel

private def row49Part96 : List GapCertificate := [
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 3 8 2,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .accepted 119 10 2 12 1,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .accepted 119 10 2 12 4]

private theorem row49Part96Valid : gapChunkValid 49 96 row49Part96 = true := by
  decide +kernel

private def row49Part128 : List GapCertificate := [
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 3 8 3,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2]

private theorem row49Part128Valid : gapChunkValid 49 128 row49Part128 = true := by
  decide +kernel

private def row49Part160 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .accepted 54 5 0 7 2,
  .accepted 12 1 9 11 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .accepted 12 1 3 8 3,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .accepted 11 1 0 5 3,
  .rejected 6 7 0,
  .rejected 4 15 2,
  .accepted 56 5 0 5 2,
  .rejected 8 9 0,
  .rejected 3 4 0]

private theorem row49Part160Valid : gapChunkValid 49 160 row49Part160 = true := by
  decide +kernel

private def row49Part192 : List GapCertificate := [
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 2 5 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 2 4 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 1 3 1,
  .rejected 4 6 0,
  .rejected 6 8 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 5 6 0]

private theorem row49Part192Valid : gapChunkValid 49 192 row49Part192 = true := by
  decide +kernel

private def row49Part224 : List GapCertificate := [
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 8 10 1,
  .accepted 56 5 8 9 0,
  .accepted 53 5 9 11 0,
  .accepted 21 2 9 11 1,
  .accepted 11 1 0 10 1,
  .accepted 12 1 0 7 4,
  .accepted 21 2 9 11 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0]

private theorem row49Part224Valid : gapChunkValid 49 224 row49Part224 = true := by
  decide +kernel

def ramseyGapRow49 : List GapCertificate :=
  row49Part0 ++ row49Part32 ++ row49Part64 ++ row49Part96 ++ row49Part128 ++ row49Part160 ++ row49Part192 ++ row49Part224

theorem ramseyGapRow49Valid : gapRowValid 49 ramseyGapRow49 = true := by
  unfold ramseyGapRow49
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row49Part0Valid ?_
  refine gapChunk_append row49Part32Valid ?_
  refine gapChunk_append row49Part64Valid ?_
  refine gapChunk_append row49Part96Valid ?_
  refine gapChunk_append row49Part128Valid ?_
  refine gapChunk_append row49Part160Valid ?_
  refine gapChunk_append row49Part192Valid ?_
  exact row49Part224Valid
