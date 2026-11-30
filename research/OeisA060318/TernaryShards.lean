import TernaryBounded

/-! Split a finite kernel check by its initial residue classes. -/

namespace A060318

structure Seed where
  exponent : ℕ
  residue : ℕ

structure Layer where
  level : ℕ
  step : ℕ
  seeds : List Seed

def rootLayer : Layer := ⟨0, 4, [⟨0,1⟩, ⟨1,2⟩]⟩

private def children (bound width k step : ℕ) (seed : Seed) : List Seed :=
  [0,1,2].filterMap fun j =>
    let n := seed.exponent+j*(2*3^k)
    let v := seed.residue*step^j%3^width
    if decide (bound < n) || ((v-1)/3^(k+1))%3 == 2 then none else some ⟨n,v⟩

def grow (bound width : ℕ) (layer : Layer) : Layer :=
  ⟨layer.level+1, layer.step^3%3^width,
    layer.seeds.flatMap (children bound width layer.level layer.step)⟩

def peel (bound width : ℕ) : ℕ → Layer → Layer
  | 0, layer => layer
  | n+1, layer => peel bound width n (grow bound width layer)

def seedCheck (bound width depth : ℕ) (layer : Layer) (seed : Seed) : Bool :=
  traverseFast bound width depth layer.level seed.exponent seed.residue layer.step

def layerCheck (bound width depth : ℕ) (layer : Layer) : Bool :=
  layer.seeds.all (seedCheck bound width depth layer)

private theorem layerCheck_grow (bound width depth : ℕ) (layer : Layer) :
    layerCheck bound width (depth+1) layer = layerCheck bound width depth (grow bound width layer) := by
  unfold layerCheck
  simp only [grow, List.all_flatMap, children, List.all_filterMap]
  congr 1
  funext seed
  simp only [seedCheck, traverseFast]
  congr 1
  funext j
  generalize h : (decide (bound < seed.exponent+j*(2*3^layer.level)) ||
    ((seed.residue*layer.step^j%3^width-1)/3^(layer.level+1))%3 == 2) = c
  cases c <;> rfl

private theorem layerCheck_peel (bound width clear depth : ℕ) (layer : Layer) :
    layerCheck bound width (clear+depth) layer =
      layerCheck bound width depth (peel bound width clear layer) := by
  induction clear generalizing layer with
  | zero => simp [peel]
  | succ p ih =>
    rw [show p+1+depth = (p+depth)+1 by omega, layerCheck_grow, peel, ih]

def frontier (bound width peelDepth : ℕ) : Layer := peel bound width peelDepth rootLayer

def shardCheck (bound width peelDepth depth block shard : ℕ) : Bool :=
  let layer := frontier bound width peelDepth
  ((layer.seeds.drop (shard*block)).take block).all (seedCheck bound width depth layer)

theorem certifiedFast_of_shards (bound width peelDepth depth block shards : ℕ)
    (hb : 0 < block) (hsize : (frontier bound width peelDepth).seeds.length ≤ shards*block)
    (hcheck : ∀ j < shards, shardCheck bound width peelDepth depth block j = true) :
    certifiedFast bound width (peelDepth+depth) = true := by
  have hroot : certifiedFast bound width (peelDepth+depth) =
      layerCheck bound width (peelDepth+depth) rootLayer := by
    simp [certifiedFast, layerCheck, rootLayer, seedCheck]
  rw [hroot, layerCheck_peel]
  let layer := frontier bound width peelDepth
  apply List.all_eq_true.mpr
  intro seed hseed
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hseed
  change layer.seeds[i]? = some seed at hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).choose
  have hj : i/block < shards := (Nat.div_lt_iff_lt_mul hb).mpr (hlt.trans_le hsize)
  have hs : seed ∈ (layer.seeds.drop ((i/block)*block)).take block := by
    apply List.mem_of_getElem?
    rw [List.getElem?_take_of_lt (Nat.mod_lt i hb), List.getElem?_drop]
    simpa only [show i/block*block+i%block = i by
      simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div i block] using hi
  exact List.all_eq_true.mp (hcheck (i/block) hj) seed hs

end A060318

#print axioms A060318.certifiedFast_of_shards
