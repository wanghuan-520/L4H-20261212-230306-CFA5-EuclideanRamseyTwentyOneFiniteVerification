import RamseyGapCheck

private def row42Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 9 11 0,
  .accepted 156 17 0 17 9,
  .accepted 10 1 0 6 2,
  .accepted 9 1 9 11 0,
  .accepted 42 5 0 3 2,
  .accepted 806 85 1 18 16,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .accepted 10 1 8 9 0,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row42Part0Valid : gapChunkValid 42 0 row42Part0 = true := by
  decide +kernel

private def row42Part32 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 7 2,
  .rejected 1 2 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 5 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .accepted 48 5 0 5 1,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 2 4 1,
  .rejected 2 4 0,
  .rejected 5 7 1,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 9 1 0 10 8,
  .rejected 0 1 0]

private theorem row42Part32Valid : gapChunkValid 42 32 row42Part32 = true := by
  decide +kernel

private def row42Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .accepted 48 5 1 13 7,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 7 8 0]

private theorem row42Part64Valid : gapChunkValid 42 64 row42Part64 = true := by
  decide +kernel

private def row42Part96 : List GapCertificate := [
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 2 5 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 2 5 2,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0]

private theorem row42Part96Valid : gapChunkValid 42 96 row42Part96 = true := by
  decide +kernel

private def row42Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 48 5 1 13 11,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 9 1 0 10 7,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 5 7 0,
  .rejected 2 4 1,
  .rejected 2 4 0,
  .rejected 9 11 1]

private theorem row42Part128Valid : gapChunkValid 42 128 row42Part128 = true := by
  decide +kernel

private def row42Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 7 1,
  .accepted 48 5 0 5 2,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 3 5 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 1 2 0,
  .rejected 4 7 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0]

private theorem row42Part160Valid : gapChunkValid 42 160 row42Part160 = true := by
  decide +kernel

private def row42Part192 : List GapCertificate := [
  .rejected 4 6 1,
  .rejected 8 10 1,
  .accepted 10 1 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .accepted 806 85 1 18 1,
  .accepted 42 5 0 3 1,
  .accepted 9 1 9 11 1,
  .accepted 10 1 0 6 1,
  .accepted 156 17 0 17 8,
  .rejected 9 11 1,
  .rejected 7 8 0,
  .rejected 2 3 0]

private theorem row42Part192Valid : gapChunkValid 42 192 row42Part192 = true := by
  decide +kernel

def ramseyGapRow42 : List GapCertificate :=
  row42Part0 ++ row42Part32 ++ row42Part64 ++ row42Part96 ++ row42Part128 ++ row42Part160 ++ row42Part192

theorem ramseyGapRow42Valid : gapRowValid 42 ramseyGapRow42 = true := by
  unfold ramseyGapRow42
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row42Part0Valid ?_
  refine gapChunk_append row42Part32Valid ?_
  refine gapChunk_append row42Part64Valid ?_
  refine gapChunk_append row42Part96Valid ?_
  refine gapChunk_append row42Part128Valid ?_
  refine gapChunk_append row42Part160Valid ?_
  exact row42Part192Valid
