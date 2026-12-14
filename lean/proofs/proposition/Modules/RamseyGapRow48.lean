import RamseyGapCheck

private def row48Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 10 1 0 6 2,
  .rejected 5 7 1,
  .accepted 72 7 1 15 6,
  .accepted 54 5 9 11 1,
  .accepted 48 5 0 3 2,
  .accepted 51 5 8 9 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 2 4 1]

private theorem row48Part0Valid : gapChunkValid 48 0 row48Part0 = true := by
  decide +kernel

private def row48Part32 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 2 5 2,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 10 2,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 3 4 0]

private theorem row48Part32Valid : gapChunkValid 48 32 row48Part32 = true := by
  decide +kernel

private def row48Part64 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 51 5 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 4 1,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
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
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0]

private theorem row48Part64Valid : gapChunkValid 48 64 row48Part64 = true := by
  decide +kernel

private def row48Part96 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 2 1,
  .accepted 54 5 0 6 1,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .accepted 54 5 0 6 2,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 5 6 0]

private theorem row48Part96Valid : gapChunkValid 48 96 row48Part96 = true := by
  decide +kernel

private def row48Part128 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 4 5 0]

private theorem row48Part128Valid : gapChunkValid 48 128 row48Part128 = true := by
  decide +kernel

private def row48Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 0 4 1,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 51 5 8 9 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 7 9 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 3 10 5,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0]

private theorem row48Part160Valid : gapChunkValid 48 160 row48Part160 = true := by
  decide +kernel

private def row48Part192 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 2 5 1,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0]

private theorem row48Part192Valid : gapChunkValid 48 192 row48Part192 = true := by
  decide +kernel

private def row48Part224 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 51 5 8 9 0,
  .accepted 48 5 0 3 1,
  .accepted 54 5 9 11 0,
  .accepted 72 7 1 15 1,
  .rejected 5 7 0,
  .accepted 10 1 0 6 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0]

private theorem row48Part224Valid : gapChunkValid 48 224 row48Part224 = true := by
  decide +kernel

def ramseyGapRow48 : List GapCertificate :=
  row48Part0 ++ row48Part32 ++ row48Part64 ++ row48Part96 ++ row48Part128 ++ row48Part160 ++ row48Part192 ++ row48Part224

theorem ramseyGapRow48Valid : gapRowValid 48 ramseyGapRow48 = true := by
  unfold ramseyGapRow48
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row48Part0Valid ?_
  refine gapChunk_append row48Part32Valid ?_
  refine gapChunk_append row48Part64Valid ?_
  refine gapChunk_append row48Part96Valid ?_
  refine gapChunk_append row48Part128Valid ?_
  refine gapChunk_append row48Part160Valid ?_
  refine gapChunk_append row48Part192Valid ?_
  exact row48Part224Valid
