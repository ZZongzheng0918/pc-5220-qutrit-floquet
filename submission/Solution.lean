import Mathlib

/- Model.lean -/
section
/- PC-5220 public theorem interface, for local type-checking only. -/
open Filter
open scoped BigOperators Matrix Topology

namespace PhysicsCommons.FloquetETH

abbrev Site (d L : ℕ) := Fin d → Fin L

abbrev Configuration (q : ℕ) (sites : Type) := sites → Fin q

abbrev Operator (q : ℕ) (sites : Type) :=
  Matrix (Configuration q sites) (Configuration q sites) ℂ

def latticeDistance {d L : ℕ} (x y : Site d L) : ℕ :=
  ∑ i : Fin d, Nat.dist (x i).val (y i).val

/-- Extend an operator on the indicated sites by the identity on the complement. -/
noncomputable def embedOperator {q : ℕ} {localSites sites : Type}
    (placement : localSites ↪ sites) (A : Operator q localSites) : Operator q sites := by
  classical
  exact fun x y =>
    if ∀ i, i ∉ Set.range placement → x i = y i then
      A (fun i => x (placement i)) (fun i => y (placement i))
    else 0

abbrev GateAlphabet (q : ℕ) {n : ℕ} (arity : Fin n → ℕ) :=
  (label : Fin n) → Operator q (Fin (arity label))

structure GatePlacement (d L : ℕ) {n : ℕ} (arity : Fin n → ℕ) where
  label : Fin n
  sites : Fin (arity label) ↪ Site d L

abbrev Circuit (d L : ℕ) {n : ℕ} (arity : Fin n → ℕ) :=
  List (List (GatePlacement d L arity))

def IsLocalCircuit {d L n : ℕ} {arity : Fin n → ℕ}
    (radius depth : ℕ) (c : Circuit d L arity) : Prop :=
  c.length ≤ depth ∧
    ∀ layer ∈ c,
      layer.Pairwise (fun a b => Disjoint (Set.range a.sites) (Set.range b.sites)) ∧
        ∀ gate ∈ layer, ∀ i j, latticeDistance (gate.sites i) (gate.sites j) ≤ radius

/-- A placement algorithm returns the ordered site coordinates and gate label for each gate. -/
def circuitRecipe {d L n : ℕ} {arity : Fin n → ℕ} (c : Circuit d L arity) :
    List (List (Fin n × List (Fin d → ℕ))) :=
  c.map fun layer => layer.map fun gate =>
    (gate.label, List.ofFn fun i axis => ((gate.sites i) axis).val)

/-- Apply the layers in list order, with the first layer acting first. -/
noncomputable def floquetOperator {d L q n : ℕ} {arity : Fin n → ℕ}
    (gates : GateAlphabet q arity) (c : Circuit d L arity) : Operator q (Site d L) :=
  (c.reverse.map fun layer =>
    (layer.map fun gate => embedOperator gate.sites (gates gate.label)).prod).prod

/-- A circuit generator with a fixed gate alphabet and bounds uniform in the box size. -/
structure LocalCircuitFamily (d q : ℕ) where
  gateCount : ℕ
  arity : Fin gateCount → ℕ
  gates : GateAlphabet q arity
  circuit : (L : ℕ) → Circuit d L arity
  radius : ℕ
  depth : ℕ
  algebraic_unitaries : ∀ label, 0 < arity label ∧ gates label ∈ Matrix.unitaryGroup _ ℂ ∧
    ∀ x y, IsAlgebraic ℚ (gates label x y)
  computable_recipe : Computable (fun L => circuitRecipe (circuit L))
  local_circuit : ∀ L, IsLocalCircuit radius depth (circuit L)

def chargeSector (d L : ℕ) {q m : ℕ} (charge : Fin q → ZMod m) (z : ZMod m) :
    Finset (Configuration q (Site d L)) :=
  Finset.univ.filter fun x => (∑ i : Site d L, charge (x i)) = z

def sectorProjector {ι : Type} [DecidableEq ι] (sector : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x => if x ∈ sector then 1 else 0

/-- Columns are a complete orthonormal basis of the sector. Phases are in turns. -/
structure OrderedSpectrum {ι : Type} [Fintype ι] (U P : Matrix ι ι ℂ) (D : ℕ) where
  angles : Fin D → ℝ
  angle_bounds : ∀ j, 0 ≤ angles j ∧ angles j < 1
  angle_order : StrictMono angles
  basis : Matrix ι (Fin D) ℂ
  orthonormal : basisᴴ * basis = 1
  spans_sector : basis * basisᴴ = P
  eigen_equation : U * basis = basis * Matrix.diagonal
    (fun j => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (angles j : ℂ)))

noncomputable def normalizedGap {D : ℕ} (angles : Fin D → ℝ) (j : Fin D) : ℝ :=
  (D : ℝ) *
    (if h : j.val + 1 < D then angles ⟨j.val + 1, h⟩ - angles j
     else 1 + angles ⟨0, Nat.zero_lt_of_lt j.isLt⟩ - angles j)

noncomputable def deviatingGaps {D : ℕ} (angles : Fin D → ℝ) (ε : ℝ) : ℕ :=
  (Finset.univ.filter fun j => ε ≤ |normalizedGap angles j - 1|).card

def UniformETHAtSize {q D : ℕ} {sites : Type} [Fintype sites] [DecidableEq sites]
    (P : Operator q sites) (basis : Matrix (Configuration q sites) (Fin D) ℂ)
    (ℓ : ℕ) (bound : ℝ) : Prop :=
  ∀ (support : Finset sites) (A : Operator q support), support.card ≤ ℓ →
    let O := embedOperator (Function.Embedding.subtype (· ∈ support)) A
    ‖Matrix.toEuclideanCLM (n := Configuration q sites) (𝕜 := ℂ) O‖ ≤ 1 →
    ∀ j k : Fin D,
      ‖(basisᴴ * O * basis) j k - (if j = k then (P * O).trace / (D : ℂ) else 0)‖ ≤ bound

def HasNonclockStrongETH {d q m : ℕ} (family : LocalCircuitFamily d q)
    (charge : Fin q → ZMod m) (z : ZMod m) : Prop :=
  let U := fun L => floquetOperator family.gates (family.circuit L)
  let P := fun L s => sectorProjector (chargeSector d L charge s)
  let D := fun L => (chargeSector d L charge z).card
  (∀ L s, Commute (U L) (P L s)) ∧
    ∃ (L₀ : ℕ) (growth ε δ : ℝ),
      1 < growth ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∃ spectrum : (L : ℕ) → L₀ ≤ L → OrderedSpectrum (U L) (P L z) (D L),
        (∀ (L : ℕ) (hL : L₀ ≤ L),
          growth ^ Fintype.card (Site d L) ≤ (D L : ℝ) ∧
          δ * (D L : ℝ) ≤ (deviatingGaps (spectrum L hL).angles ε : ℝ)) ∧
        ∀ ℓ : ℕ, ∃ bound : ℕ → ℝ, Tendsto bound atTop (𝓝 0) ∧
          ∀ (L : ℕ) (hL : L₀ ≤ L),
            0 ≤ bound L ∧ UniformETHAtSize (P L z) (spectrum L hL).basis ℓ (bound L)

end PhysicsCommons.FloquetETH
end

/- Sector.lean -/
section
open PhysicsCommons.FloquetETH
namespace QutritETH

def parity : Fin 3 → ZMod 2 := fun a => if a = 2 then 1 else 0

theorem parity_nonconstant : ∃ a b, parity a ≠ parity b := by
  exact ⟨0, 2, by decide⟩

def sign2 (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem sign2_add : ∀ a b, sign2 (a+b) = sign2 a * sign2 b := by decide

theorem sign2_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    sign2 (∑ i ∈ s, f i) = ∏ i ∈ s, sign2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign2]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign2_add, ih]

theorem parity_sum (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ x : ι → Fin 3, sign2 (∑ i, parity (x i)) = 1 := by
  have a : ∑ t : Fin 3, sign2 (parity t) = 1 := by
    rw [Fin.sum_univ_three]
    decide
  simp_rw [sign2_sum]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Fin 3) (fun _ t => sign2 (parity t))]
  simp [a]

theorem chain_card (L : ℕ) : Fintype.card (Site 1 L) = L := by
  simp [Site]

theorem even_card (L : ℕ) :
    2 * (chargeSector 1 L parity 0).card = 3^L + 1 := by
  let X := Configuration 3 (Site 1 L)
  let f : X → ZMod 2 := fun x => ∑ i, parity (x i)
  have eq (x : X) : (2:ℤ) * (if f x = 0 then 1 else 0) = 1 + sign2 (f x) := by
    unfold sign2
    split <;> norm_num
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl (fun i _ => eq i)
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.sum_add_distrib] at h
  have hX : Fintype.card X = 3^L := by
    change Fintype.card (Site 1 L → Fin 3) = _
    rw [Fintype.card_fun, Fintype.card_fin, chain_card]
  have hf : (∑ x : X, sign2 (f x)) = 1 := parity_sum (Site 1 L)
  rw [hf, Finset.sum_const, Finset.card_univ, hX, nsmul_eq_mul, mul_one] at h
  change 2 * (Finset.univ.filter (fun x : X => f x = 0)).card = 3^L + 1
  exact_mod_cast h

end QutritETH
end

/- Support.lean -/
section
open PhysicsCommons.FloquetETH Finset
namespace QutritETH
abbrev Digit := ZMod 3 × ZMod 3
abbrev Labels (L : ℕ) := Site 1 L → Digit

variable {L : ℕ}

def supp (v : Labels L) := univ.filter (fun i => v i ≠ 0)
def wt (v : Labels L) := (supp v).card

def extend (s : Finset (Site 1 L)) (x : s → Digit) : Labels L :=
  fun i => if h : i ∈ s then x ⟨i,h⟩ else 0

def localSet (s : Finset (Site 1 L)) : Finset (Labels L) :=
  univ.image (extend s)

theorem extend_inj (s : Finset (Site 1 L)) : Function.Injective (extend s) := by
  intro x y h
  funext i
  have e := congrFun h i.val
  simpa [extend] using e

theorem local_card (s : Finset (Site 1 L)) : (localSet s).card = 9^s.card := by
  unfold localSet
  rw [card_image_of_injOn (extend_inj s).injOn, card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_prod, ZMod.card]

theorem mem_localSet (s : Finset (Site 1 L)) (v : Labels L) :
    v ∈ localSet s ↔ supp v ⊆ s := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (by simp [extend,hn])
  · intro h
    apply mem_image.mpr
    refine ⟨fun i => v i.val, mem_univ _, ?_⟩
    funext i
    unfold extend
    split
    · rfl
    next hi =>
      symm
      by_contra hv
      exact hi (h (mem_filter.mpr ⟨mem_univ _,hv⟩))

theorem zero_local (s : Finset (Site 1 L)) : (0 : Labels L) ∈ localSet s := by
  rw [mem_localSet]
  simp [supp]

theorem wt_sub (v w : Labels L) : wt (v-w) ≤ wt v + wt w := by
  apply le_trans _ (card_union_le (supp v) (supp w))
  apply card_le_card
  intro i hi
  by_contra hn
  simp [supp] at hn
  exact (mem_filter.mp hi).2 (by simp [hn.1,hn.2])

def Doubles (M : Labels L → Labels L) := ∀ v, wt (M v) ≤ 2*wt v

theorem lightcone (A B : Labels L → Labels L) (ha : Doubles A) (hb : Doubles B)
    (v : Labels L) : wt (B (A v) - v) ≤ 5 * wt v := by
  have e := wt_sub (B (A v)) v
  have a := ha v
  have b := hb (A v)
  omega

theorem fixed_weight (v : Labels L) (h : ∀ i, v i ≠ 0) : wt v = L := by
  unfold wt supp
  rw [filter_true_of_mem (fun i _ => h i), card_univ, chain_card]

theorem local_detect {K : Type} [Field K] (A B : Labels L → Labels L)
    (ha : Doubles A) (hb : Doubles B)
    (hf : ∀ v, B (A v) = v → v ≠ 0 → ∀ i, v i ≠ 0)
    (p : Labels L →+ K)
    (hk : ∀ v, p v = 0 → B (A (B (A v) - v)) = B (A v) - v)
    (s : Finset (Site 1 L)) (hs : 5*s.card < L)
    (v : Labels L) (hv : v ∈ localSet s) (hz : p v = 0) : v = 0 := by
  have e : wt v ≤ s.card := card_le_card ((mem_localSet s v).mp hv)
  by_contra hn
  by_cases h : B (A v) = v
  · have := fixed_weight v (hf v h hn)
    omega
  · have d := fixed_weight _ (hf _ (hk v hz) (sub_ne_zero.mpr h))
    have := lightcone A B ha hb v
    omega
end QutritETH
end

/- Alternating.lean -/
section
open PhysicsCommons.FloquetETH Finset
namespace QutritETH
variable {L : ℕ}

def bracket (v w : Labels L) : ZMod 3 := ∑ i, ((v i).2 * (w i).1 - (v i).1 * (w i).2)

theorem bracket_add (u v w : Labels L) : bracket (u+v) w = bracket u w + bracket v w := by
  unfold bracket
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
  ring

theorem bracket_neg (v w : Labels L) : bracket (-v) w = -bracket v w := by
  simp [bracket, ← Finset.sum_neg_distrib, sub_eq_add_neg,add_comm]

theorem bracket_swap (v w : Labels L) : bracket v w = -bracket w v := by
  simp [bracket, mul_comm]

theorem bracket_right (u v w : Labels L) : bracket u (v+w) = bracket u v + bracket u w := by
  rw [bracket_swap,bracket_add,neg_add,← bracket_swap,← bracket_swap]

theorem bracket_left_sub (u v w : Labels L) :
    bracket (u-v) w = bracket u w - bracket v w := by
  rw [sub_eq_add_neg,bracket_add,bracket_neg,sub_eq_add_neg]

theorem bracket_perfect (v : Labels L) (h : ∀ w, bracket v w = 0) : v = 0 := by
  classical
  have col (i : Site 1 L) (a b : ZMod 3) : (v i).2*a - (v i).1*b = 0 := by
    have e := h (fun j => if j = i then (a,b) else (0,0))
    unfold bracket at e
    rw [Finset.sum_eq_single_of_mem i (mem_univ _)] at e
    · simpa using e
    · intro j _ hj; simp [hj]
  funext i
  apply Prod.ext
  · simpa using col i 0 1
  · simpa using col i 1 0

theorem bracket_preserved {M : Labels L → Labels L}
    (hm : ∀ v w, bracket (M v) (M w) = bracket v w)
    (v w : Labels L) (n : ℕ) : bracket (M^[n] v) (M^[n] w) = bracket v w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hm,ih]

theorem trits : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide

theorem bracket_unique (δ : Labels L →+ ZMod 3) (t : Labels L) (ht : δ t = 1)
    (v : Labels L) (hv : ∀ w, δ w = 0 → bracket v w = 0)
    (hz : bracket v t = 0) : v = 0 := by
  apply bracket_perfect
  intro w
  rcases trits (δ w) with e | e | e
  · exact hv w e
  · have h := hv (w-t) (by rw [map_sub,e,ht,sub_self])
    rw [sub_eq_add_neg,bracket_right,bracket_swap v (-t),bracket_neg,
      bracket_swap t v,hz] at h
    simpa using h
  · have h := hv (w+t) (by rw [map_add,e,ht,neg_add_cancel])
    rwa [bracket_right,hz,add_zero] at h

theorem annihilator_line (δ : Labels L →+ ZMod 3) (t : Labels L) (ht : δ t = 1)
    (e : Labels L) (hne : e ≠ 0) (he : ∀ w, δ w = 0 → bracket e w = 0)
    (v : Labels L) (hv : ∀ w, δ w = 0 → bracket v w = 0) :
    v ∈ ({0,e,-e} : Finset (Labels L)) := by
  have ha : bracket e t ≠ 0 := fun h => hne (bracket_unique δ t ht e he h)
  have cases : ∀ a b : ZMod 3, b ≠ 0 → a = 0 ∨ a = b ∨ a = -b := by decide
  simp only [mem_insert,mem_singleton]
  rcases cases (bracket v t) _ ha with h | h | h
  · exact Or.inl (bracket_unique δ t ht v hv h)
  · right; left
    apply sub_eq_zero.mp
    apply bracket_unique δ t ht
    · intro w hw; rw [bracket_left_sub,hv w hw,he w hw,sub_self]
    · rw [bracket_left_sub,h,sub_self]
  · right; right
    apply sub_eq_zero.mp
    apply bracket_unique δ t ht
    · intro w hw; rw [bracket_left_sub,bracket_neg,hv w hw,he w hw,neg_zero,sub_self]
    · rw [bracket_left_sub,bracket_neg,h,sub_self]
end QutritETH
end

/- Character.lean -/
section
open Finset
namespace QutritETH
noncomputable def root3 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (↑(3 : ℕ) : ℂ))
theorem root3_primitive : IsPrimitiveRoot root3 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

noncomputable def chi (x : ZMod 3) : ℂ := root3 ^ x.val

@[simp] theorem chi_zero : chi 0 = 1 := by simp [chi]
@[simp] theorem chi_norm (x : ZMod 3) : ‖chi x‖ = 1 := by
  simp [chi,root3_primitive.norm'_eq_one (by decide)]

theorem chi_ne (x : ZMod 3) : chi x ≠ 0 := by
  intro h
  have e := chi_norm x
  simp [h] at e

theorem chi_inj : Function.Injective chi := by
  intro x y h
  exact ZMod.val_injective 3 (root3_primitive.pow_inj x.val_lt y.val_lt h)

theorem chi_add (x y : ZMod 3) : chi (x+y) = chi x * chi y := by
  unfold chi
  rw [ZMod.val_add,← pow_add]
  have e := pow_mod_orderOf root3 (x.val+y.val)
  rwa [← root3_primitive.eq_orderOf] at e

theorem chi_star (x : ZMod 3) : star (chi x) = chi (-x) := by
  apply mul_left_cancel₀ (chi_ne x)
  rw [← chi_add,add_neg_cancel,chi_zero,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,chi_norm]
  norm_num

theorem chi_sum {I : Type} (s : Finset I) (x : I → ZMod 3) :
    chi (∑ i ∈ s, x i) = ∏ i ∈ s, chi (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,chi_add,ih]

theorem char_cancel (x : ZMod 3) (h : x ≠ 0) : ∑ i : ZMod 3, chi (x*i) = 0 := by
  have e := Equiv.sum_comp (Equiv.addRight (1 : ZMod 3)) (fun i => chi (x*i))
  simp only [Equiv.coe_addRight,mul_add,mul_one,chi_add,← Finset.sum_mul] at e
  by_contra hz
  have : chi x = 1 := mul_left_cancel₀ hz (e.trans (mul_one _).symm)
  exact h (chi_inj (this.trans chi_zero.symm))

theorem three_zero : (3:ZMod 3) = 0 := by decide

end QutritETH
end

/- MatrixBound.lean -/
section
open scoped Matrix
open Finset Matrix

namespace QutritETH

variable {ι J : Type} [Fintype ι]

theorem col_sq (A : Matrix ι J ℂ) (k : J) :
    (Aᴴ * A) k k = ↑(∑ i, ‖A i k‖^2) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]

variable [DecidableEq J]

theorem unit_col (B : Matrix ι J ℂ) (hb : Bᴴ * B = 1) (j : J) :
    ∑ i, ‖B i j‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [← col_sq, hb, Matrix.one_apply_eq, Complex.ofReal_one]

theorem contract_col {α : Type} [Fintype α] (x y : α → ℂ) (hy : ∑ i, ‖y i‖^2 = 1) :
    ‖∑ i, x i * y i‖ ^ 2 ≤ ∑ i, ‖x i‖^2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  rw [hy, mul_one] at e
  apply le_trans _ e
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul] using norm_sum_le univ (fun i => x i * y i)

theorem contract_left (B : Matrix ι J ℂ) (hb : Bᴴ * B = 1) (A : Matrix ι ι ℂ)
    (j k : J) : ‖(Bᴴ * A * B) j k‖ ^ 2 ≤ ∑ i, ‖(A * B) i k‖^2 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [mul_comm (Bᴴ j _)]
  apply contract_col
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact unit_col B hb j

theorem contract_right (B : Matrix ι J ℂ) (hb : Bᴴ * B = 1) (A : Matrix ι ι ℂ)
    (k : J) : ∑ i, ‖(A * B) i k‖^2 ≤ (Aᴴ * A).trace.re := by
  unfold Matrix.trace
  rw [Complex.re_sum]
  simp only [Matrix.diag_apply, col_sq, Complex.ofReal_re]
  rw [Finset.sum_comm (f := fun i j => ‖A j i‖ ^ 2)]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.mul_apply]
  exact contract_col _ _ (unit_col B hb k)

theorem fourth_entry (B : Matrix ι J ℂ) (hb : Bᴴ * B = 1) (A : Matrix ι ι ℂ)
    (j k : J) : ‖(Bᴴ * A * B) j k‖ ^ 4 ≤ ‖(Aᴴ * A * (Aᴴ * A)).trace‖ := by
  have adj : (Aᴴ * A)ᴴ = Aᴴ * A := by simp
  have eq : Bᴴ * (Aᴴ * A) * B = (A * B)ᴴ * (A * B) := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have a := contract_left B hb A j k
  have b := contract_left B hb (Aᴴ * A) k k
  rw [eq, col_sq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at b
  have c := contract_right B hb (Aᴴ * A) k
  rw [adj] at c
  rw [show 4 = 2*2 by rfl, pow_mul]
  exact le_trans (pow_le_pow_left₀ (by positivity) a 2)
    (b.trans (c.trans (Complex.re_le_norm _)))

end QutritETH
end

/- PairSums.lean -/
section
/-! Norm-circle pairing, independent of the circuit representation. -/
namespace QutritETH

section
variable {K : Type*} [Field K] (σ : K →+* K)

theorem norm_pair_product {x y r : K}
    (hx : x * σ x = r) (hy : y * σ y = r) :
    (x*y) * σ (x+y) = (x+y)*r := by
  rw [map_add]
  calc
    x*y*(σ x + σ y) = y*(x*σ x) + x*(y*σ y) := by ring
    _ = (x+y)*r := by rw [hx,hy]; ring

theorem norm_pair_unique {a b c d r : K}
    (ha : a * σ a = r) (hb : b * σ b = r)
    (hc : c * σ c = r) (hd : d * σ d = r)
    (hs : a+b=c+d) (hz : a+b ≠ 0) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have nz : σ (a+b) ≠ 0 := by
    intro h
    apply hz
    apply σ.injective
    simpa using h
  have hp : a*b=c*d := by
    apply mul_right_cancel₀ nz
    rw [norm_pair_product σ ha hb, hs, norm_pair_product σ hc hd]
  have h : (a-c)*(a-d) = 0 := by
    calc
      (a-c)*(a-d) = a*a-a*(c+d)+c*d := by ring
      _ = 0 := by rw [←hs,←hp]; ring
  rcases mul_eq_zero.mp h with h | h
  · have e := sub_eq_zero.mp h
    subst c
    exact Or.inl ⟨rfl,add_left_cancel hs⟩
  · have e := sub_eq_zero.mp h
    subst d
    rw [add_comm c a] at hs
    exact Or.inr ⟨rfl,add_left_cancel hs⟩

theorem two_pairs {s r : K} (hs : s ≠ 0) (F : Finset (K × K))
    (hp : ∀ t ∈ F, t.1 * σ t.1 = r ∧ t.2 * σ t.2 = r ∧ t.1 + t.2 = s) :
    F.card ≤ 2 := by
  classical
  by_cases hn : F.Nonempty
  · obtain ⟨p,pm⟩ := hn
    obtain ⟨h1,h2,h3⟩ := hp p pm
    have sub : F ⊆ ({p,p.swap} : Finset (K × K)) := by
      intro q hq
      obtain ⟨g1,g2,g3⟩ := hp q hq
      have hz : q.1+q.2 ≠ 0 := by rwa [g3]
      rcases norm_pair_unique σ g1 g2 h1 h2 (g3.trans h3.symm) hz with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h.1 h.2))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (show q = p.swap from Prod.ext h.1 h.2)))
    have bound : ({p,p.swap} : Finset (K × K)).card ≤ 2 := by
      simpa using (Finset.card_insert_le p ({p.swap} : Finset (K × K)))
    exact (Finset.card_le_card sub).trans bound
  · have e := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [e]
end

theorem energy_bound {α : Type*} [DecidableEq α] (U : Finset α) (r : α → ℕ)
    (zero : α) (N : ℕ) (hz : zero ∈ U)
    (hzero : r zero ≤ N) (htot : ∑ i ∈ U, r i = N*N)
    (h2 : ∀ i ∈ U, i ≠ zero → r i ≤ 2) :
    ∑ i ∈ U, (r i)^2 ≤ 3*N^2 := by
  have other : ∑ i ∈ U.erase zero, (r i)^2 ≤ ∑ i ∈ U.erase zero, 2*r i := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (h2 i hmem hne)
  rw [← Finset.mul_sum] at other
  have subtotal : ∑ i ∈ U.erase zero, r i ≤ N*N := by
    rw [← htot]
    exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have e := Finset.add_sum_erase U (fun i => (r i)^2) hz
  rw [← e]
  nlinarith [Nat.pow_le_pow_left hzero 2]

end QutritETH
end

/- Energy.lean -/
section
open Finset

namespace QutritETH

variable {K T : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype T]

def pairValue (u : T → K) (p : T × T) := u p.1 + u p.2
def reprs (u : T → K) (s : K) : ℕ :=
  (univ.filter (fun p => pairValue u p = s)).card

theorem circle_energy (σ : K →+* K) (u : T → K) (r : K)
    (hu : Function.Injective u) (hc : ∀ i, u i * σ (u i) = r) :
    ∑ s : K, (reprs u s)^2 ≤ 3 * (Fintype.card T)^2 := by
  apply energy_bound univ (reprs u) 0 _ (mem_univ _)
  · apply le_trans (card_le_card_of_injOn Prod.fst (t := (univ : Finset T))
      (fun _ _ => mem_univ _) ?_) (card_univ.le)
    intro p hp q hq e
    apply Prod.ext e
    apply hu
    have a := (mem_filter.mp hp).2
    have b := (mem_filter.mp hq).2
    unfold pairValue at a b
    rw [e] at a
    exact add_left_cancel (a.trans b.symm)
  · unfold reprs
    rw [sum_card_fiberwise_eq_card_filter (univ : Finset (T × T)) univ (pairValue u)]
    simp
  · intro s _ hs
    let P := univ.filter (fun p => pairValue u p = s)
    let g : T × T → K × K := fun p => (u p.1,u p.2)
    have hg : Set.InjOn g P := by
      intro p _ q _ h
      exact Prod.ext (hu (congrArg Prod.fst h)) (hu (congrArg Prod.snd h))
    change P.card ≤ 2
    rw [← card_image_of_injOn hg]
    apply two_pairs σ (r := r) hs
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact ⟨hc _, hc _, (mem_filter.mp hp).2⟩

theorem circle_collisions (σ : K →+* K) (u : T → K) (r : K)
    (hu : Function.Injective u) (hc : ∀ i, u i * σ (u i) = r) :
    (∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T,
      if u a + u c = u b + u d then (1:ℕ) else 0) ≤ 3 * (Fintype.card T)^2 := by
  have h := circle_energy σ u r hu hc
  let f := pairValue u
  have e : (∑ p : T × T, reprs u (f p)) = ∑ s : K, (reprs u s)^2 := by
    rw [← sum_fiberwise univ f (fun p => reprs u (f p))]
    apply sum_congr rfl
    intro s _
    calc
      _ = ∑ _p ∈ univ.filter (fun p => f p = s), reprs u s := by
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ = (reprs u s)^2 := by rw [sum_const, smul_eq_mul, pow_two]; rfl
  apply le_trans _ h
  rw [← e, Fintype.sum_prod_type]
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  have aux : reprs u (f (a,c)) =
      ∑ p : T × T, if f p = f (a,c) then (1:ℕ) else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  rw [aux, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  simp only [f, pairValue, eq_comm (a := u a + u c)]

end QutritETH
end

/- Moment.lean -/
section
open Matrix Finset
open scoped Matrix
namespace QutritETH
variable {ι T K J : Type} [Fintype ι] [Fintype T] [Field K] [Fintype K]

theorem fourth_expansion (A : T → Matrix ι ι ℂ) :
    let C := ∑ t, A t
    (Cᴴ * C * (Cᴴ * C)).trace =
    ∑ a, ∑ b, ∑ c, ∑ d, ((A a)ᴴ * A b * ((A c)ᴴ * A d)).trace := by
  dsimp
  have e : (∑ t, A t)ᴴ * (∑ t, A t) = ∑ a, ∑ b, (A a)ᴴ * A b := by
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    simp only [Matrix.mul_sum]
  rw [e]
  simp only [Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.trace_sum]

theorem moment_sum (σ : K →+* K) (u : T → K) (r : K)
    (hu : Function.Injective u) (hc : ∀ i, u i * σ (u i) = r)
    (A : T → Matrix ι ι ℂ)
    (hz : ∀ a b c d, u a + u c ≠ u b + u d →
        ((A a)ᴴ * A b * ((A c)ᴴ * A d)).trace = 0)
    (hb : ∀ a b c d, ‖((A a)ᴴ * A b * ((A c)ᴴ * A d)).trace‖ ≤ Fintype.card ι) :
    let C := ∑ t, A t
    ‖(Cᴴ * C * (Cᴴ * C)).trace‖ ≤ (3:ℝ) * (Fintype.card T)^2 * Fintype.card ι := by
  classical
  dsimp only
  rw [fourth_expansion]
  have aux := circle_collisions σ u r hu hc
  have bound := Nat.mul_le_mul_right (Fintype.card ι) aux
  have h := Nat.cast_le (α := ℝ) |>.mpr bound
  push_cast at h
  apply le_trans _ h
  simp only [Finset.sum_mul]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro a _
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro b _
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro c _
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro d _
  by_cases e : u a + u c = u b + u d
  · simpa [e] using hb a b c d
  · simp [e,hz a b c d e]

theorem orbit_fourth [DecidableEq J] (σ : K →+* K) (u : T → K) (r : K)
    (hu : Function.Injective u) (hc : ∀ i, u i * σ (u i) = r)
    (A : T → Matrix ι ι ℂ)
    (hz : ∀ a b c d, u a + u c ≠ u b + u d →
        ((A a)ᴴ * A b * ((A c)ᴴ * A d)).trace = 0)
    (hb : ∀ a b c d, ‖((A a)ᴴ * A b * ((A c)ᴴ * A d)).trace‖ ≤ Fintype.card ι)
    (B : Matrix ι J ℂ) (ho : Bᴴ * B = 1) (j k : J) (w : ℂ)
    (hw : ∀ t, (Bᴴ * A t * B) j k = w)
    (Q : ℕ) (hq : Fintype.card ι = 3*Q) (hn : Fintype.card T = Q+1) :
    ‖w‖^4 ≤ 9*(Q:ℝ)/((Q:ℝ)+1)^2 := by
  have h := (fourth_entry B ho (∑ t, A t) j k).trans (moment_sum σ u r hu hc A hz hb)
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply] at h
  simp only [hw, sum_const, card_univ, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, hn, hq] at h
  push_cast at h
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < ((Q:ℝ)+1)^2 by positivity)).mp
  linarith only [h]

end QutritETH
end

/- Weyl.lean -/
section
open Matrix
open scoped Matrix
namespace QutritETH

variable {V ι : Type} [AddCommGroup V] [Fintype ι] [DecidableEq ι]

structure WeylSystem (V ι : Type) [AddCommGroup V] [Fintype ι] [DecidableEq ι] where
  W : V → Matrix ι ι ℂ
  ident : W 0 = 1
  adj : ∀ a, (W a)ᴴ = W (-a)
  prod : ∀ a b, ∃ z : ℂ, ‖z‖ = 1 ∧ W a * W b = z • W (a+b)
  traceless : ∀ a, a ≠ 0 → (W a).trace = 0

namespace WeylSystem
variable (S : WeylSystem V ι)

def Label (A : Matrix ι ι ℂ) (v : V) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ A = z • S.W v

variable {S}
theorem Label.mul {A B : Matrix ι ι ℂ} {a b : V} (ha : S.Label A a) (hb : S.Label B b) :
    S.Label (A * B) (a+b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  obtain ⟨z,hz,e⟩ := S.prod a b
  refine ⟨x*(y*z), by simp [hx,hy,hz], ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, smul_smul, mul_assoc]

theorem Label.star {A : Matrix ι ι ℂ} {a : V} (ha : S.Label A a) :
    S.Label Aᴴ (-a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨Star.star x, by rwa [norm_star], by rw [conjTranspose_smul, S.adj]⟩

theorem Label.tr {A : Matrix ι ι ℂ} {a : V} (ha : S.Label A a) (h : a ≠ 0) :
    A.trace = 0 := by
  obtain ⟨x,_,rfl⟩ := ha
  rw [trace_smul, S.traceless a h, smul_zero]

theorem Label.tr_le {A : Matrix ι ι ℂ} {a : V} (ha : S.Label A a) :
    ‖A.trace‖ ≤ Fintype.card ι := by
  by_cases h : a = 0
  · obtain ⟨x,hx,rfl⟩ := ha
    simp [h,S.ident,trace_smul,trace_one,hx]
  · rw [ha.tr h, norm_zero]; positivity

variable (S)
theorem fourth_from_labels {K T J : Type} [Field K] [Fintype K] [Fintype T] [DecidableEq J]
    (σ : K →+* K) (p : V →+ K) (v : T → V) (r : K)
    (hu : Function.Injective (fun t => p (v t)))
    (hc : ∀ i, p (v i) * σ (p (v i)) = r)
    (A : T → Matrix ι ι ℂ) (ha : ∀ t, S.Label (A t) (v t))
    (B : Matrix ι J ℂ) (ho : Bᴴ * B = 1) (j k : J) (w : ℂ)
    (hw : ∀ t, (Bᴴ * A t * B) j k = w)
    (Q : ℕ) (hq : Fintype.card ι = 3*Q) (hn : Fintype.card T = Q+1) :
    ‖w‖^4 ≤ 9*(Q:ℝ)/((Q:ℝ)+1)^2 := by
  have e (a b c d : T) := ((ha a).star.mul (ha b)).mul ((ha c).star.mul (ha d))
  apply orbit_fourth σ (fun t => p (v t)) r hu hc A _ _ B ho j k w hw Q hq hn
  · intro a b c d h
    apply (e a b c d).tr
    intro he
    apply h
    rw [← map_add, ← map_add]
    apply congrArg p
    apply sub_eq_zero.mp
    calc
      _ = -(-v a + v b + (-v c + v d)) := by abel
      _ = 0 := by rw [he,neg_zero]
  · exact fun a b c d => (e a b c d).tr_le

end WeylSystem
end QutritETH
end

/- Dynamics.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix

namespace QutritETH

variable {V K ι : Type} [AddCommGroup V] [Field K] [Fintype K]
  [Fintype ι] [DecidableEq ι] {D : ℕ} {U P : Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem phase_step (E : OrderedSpectrum U P D)
    (X Y : Matrix ι ι ℂ) (h : Uᴴ * Y * U = X) (j k : Fin D) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      z * (E.basisᴴ * Y * E.basis) j k = (E.basisᴴ * X * E.basis) j k := by
  let d := fun i => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (E.angles i : ℂ))
  have hd (i) : ‖d i‖ = 1 := by simp [d, Complex.norm_exp]
  have e : E.basisᴴ * X * E.basis =
      diagonal (star d) * (E.basisᴴ * Y * E.basis) * diagonal d := by
    calc
      _ = (U * E.basis)ᴴ * Y * (U * E.basis) := by
        rw [← h, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [E.eigen_equation, conjTranspose_mul, diagonal_conjTranspose]
        simp only [Matrix.mul_assoc, d]
  refine ⟨star (d j) * d k, by simp [hd], ?_⟩
  rw [e, mul_diagonal, diagonal_mul, Pi.star_apply]
  ring

theorem phase_iter (E : OrderedSpectrum U P D)
    (S : WeylSystem V ι) (M : V → V)
    (hm : ∀ v, Uᴴ * S.W (M v) * U = S.W v) (v : V) (j k : Fin D) (n : ℕ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      z * (E.basisᴴ * S.W (M^[n] v) * E.basis) j k =
        (E.basisᴴ * S.W v * E.basis) j k := by
  induction n with
  | zero => exact ⟨1,norm_one,one_mul _⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,hf⟩ := phase_step E _ _ (hm (M^[n] v)) j k
    exact ⟨x*y, by simp [hx,hy], by rw [Function.iterate_succ_apply', mul_assoc, hf, he]⟩

theorem orbit_estimate (E : OrderedSpectrum U P D) (S : WeylSystem V ι) (M : V → V)
    (hm : ∀ v, Uᴴ * S.W (M v) * U = S.W v)
    (p : V →+ K) (σ : K →+* K) (ζ : K) (Q : ℕ)
    (hq : Fintype.card ι = 3*Q) (hn : orderOf ζ = Q+1)
    (hζ : ζ * σ ζ = 1) (hp : ∀ v, p (M v) = ζ * p v)
    (v : V) (hv : p v ≠ 0) (j k : Fin D) :
    ‖(E.basisᴴ * S.W v * E.basis) j k‖^4 ≤ 9*(Q:ℝ)/((Q:ℝ)+1)^2 := by
  have e (n : ℕ) : p (M^[n] v) = ζ^n * p v := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hp, ih, pow_succ', mul_assoc]
  let w := fun i : Fin (Q+1) => M^[i.val] v
  have hu : Function.Injective (fun i => p (w i)) := by
    intro i l h
    change p (M^[i.val] v) = p (M^[l.val] v) at h
    rw [e,e] at h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := ζ) _ _ (mul_right_cancel₀ hv h)
    · exact Set.mem_Iio.mpr (hn.symm ▸ i.isLt)
    · exact Set.mem_Iio.mpr (hn.symm ▸ l.isLt)
  have hc (i : Fin (Q+1)) : p (w i) * σ (p (w i)) = p v * σ (p v) := by
    unfold w
    rw [e, map_mul, map_pow, mul_mul_mul_comm, ← mul_pow, hζ, one_pow, one_mul]
  choose z hz he using phase_iter E S M hm v j k
  let A := fun i : Fin (Q+1) => z i.val • S.W (w i)
  have ha (i) : S.Label (A i) (w i) := ⟨_,hz _,rfl⟩
  apply S.fourth_from_labels σ p w _ hu hc A ha E.basis E.orthonormal j k _ _ Q hq
    (Fintype.card_fin _)
  intro i
  unfold A
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  exact he _

end QutritETH
end

/- Thermal.lean -/
section
open PhysicsCommons.FloquetETH
open Matrix Finset
open scoped Matrix

namespace QutritETH
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

theorem unit_entry (B : Matrix ι (Fin D) ℂ) (hb : Bᴴ * B = 1)
    (O : Matrix ι ι ℂ) (hO : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ≤ 1) (j k : Fin D) :
    ‖(Bᴴ * O * B) j k‖ ≤ 1 := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => B i k)
  have hv : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact unit_col B hb k
  have ht := (Matrix.toEuclideanCLM (𝕜 := ℂ) O).le_opNorm v
  have ha := ht.trans (mul_le_mul_of_nonneg_right hO (norm_nonneg _))
  rw [one_mul] at ha
  have h := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [hv, EuclideanSpace.norm_sq_eq] at h
  unfold v at h
  rw [Matrix.toEuclideanCLM_toLp] at h
  have e : ∑ i, ‖(O * B) i k‖ ^ 2 ≤ 1 := h
  have g := (contract_left B hb O j k).trans e
  nlinarith

theorem mean_bound (Y : Matrix (Fin D) (Fin D) ℂ) (r : ℝ) (hD : 0 < D)
    (h : ∀ i, ‖Y i i‖ ≤ r) : ‖Y.trace / (D:ℂ)‖ ≤ r := by
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (norm_sum_le _ _)
  have e := Finset.sum_le_sum (s := univ) (fun i _ => h i)
  simpa only [Matrix.diag_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using e

theorem thermal_error (B : Matrix ι (Fin D) ℂ) (hb : Bᴴ * B = 1)
    (P O : Matrix ι ι ℂ) (hp : B * Bᴴ = P)
    (c : ℂ) (r : ℝ)
    (hc : ∀ j k, ‖(Bᴴ * (O - c • (1 : Matrix ι ι ℂ)) * B) j k‖ ≤ r)
    (j k : Fin D) :
    ‖(Bᴴ * O * B) j k - (if j = k then (P * O).trace / (D:ℂ) else 0)‖ ≤ 2*r := by
  have hD : 0 < D := Nat.zero_lt_of_lt j.isLt
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hb] at hc
  have er : 0 ≤ r := (norm_nonneg _).trans (hc j k)
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl, ← hp, Matrix.mul_assoc B Bᴴ O, Matrix.trace_mul_comm B]
    have m := mean_bound (Bᴴ * O * B - c • (1 : Matrix (Fin D) (Fin D) ℂ)) r hD
      (fun i => hc i i)
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, sub_div, mul_div_cancel_right₀ _
        (show (D:ℂ) ≠ 0 by exact_mod_cast hD.ne')] at m
    have a := hc j j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at a
    exact (norm_sub_le_norm_sub_add_norm_sub _ c _).trans (by rw [norm_sub_rev c]; linarith)
  · have a := hc j k
    simp [h] at a
    simp only [ite_eq_right h, sub_zero]
    linarith
end QutritETH
end

/- ErrorBounds.lean -/
section
/-! Quantitative part of the uniform estimate. The input fourth-moment
bound must still be supplied by the matrix and label-orbit calculation. -/
namespace QutritETH

theorem decay_floor (L : ℕ) :
    (1:ℝ) ≤ (3:ℝ)^L * (((5:ℝ)/6)^L)^4 := by
  rw [←pow_mul, Nat.mul_comm L 4, pow_mul, ←mul_pow]
  exact one_le_pow₀ (by norm_num)

theorem weighted_fourth (L : ℕ) (Q x : ℝ) (hq : 0 < Q)
    (hL : (3:ℝ)^L = 3*Q)
    (hx : x^4 ≤ 9*Q/(Q+1)^2) :
    x ≤ 3 * ((5:ℝ)/6)^L := by
  let y := ((5:ℝ)/6)^L
  have h0 : 1 ≤ 3*Q*y^4 := by simpa only [hL,y] using decay_floor L
  have h1 : x^4 * (Q+1)^2 ≤ 9*Q := (le_div_iff₀ (by positivity)).mp hx
  have h2 : x^4 * Q^2 ≤ 9*Q := by
    apply le_trans _ h1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have h3 : x^4 * Q ≤ 9 := by
    apply (mul_le_mul_iff_left₀ hq).mp
    nlinarith
  have h4 : x^4 ≤ (3*y)^4 := by
    apply (mul_le_mul_iff_left₀ hq).mp
    nlinarith [show 0 ≤ Q*y^4 by positivity]
  by_contra h
  have h5 : 3*y < x := lt_of_not_ge h
  have h6 : 0 ≤ 3*y := by unfold y; positivity
  exact (not_lt_of_ge h4) (pow_lt_pow_left₀ h5 h6 (by norm_num))

theorem thermal_term (L : ℕ) (Q : ℝ) (hq : 0 < Q)
    (hL : (3:ℝ)^L = 3*Q) :
    1 / (3*Q+1) ≤ ((5:ℝ)/6)^L := by
  have h : (1:ℝ) ≤ (3:ℝ)^L * ((5:ℝ)/6)^L := by
    rw [←mul_pow]
    exact one_le_pow₀ (by norm_num)
  rw [hL] at h
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [show (0:ℝ) ≤ ((5:ℝ)/6)^L by positivity]

theorem local_envelope (L k : ℕ) (Q x err : ℝ) (hq : 0 < Q)
    (hL : (3:ℝ)^L = 3*Q)
    (hx : x^4 ≤ 9*Q/(Q+1)^2)
    (he : err ≤ 3^k * (x+1/(3*Q+1))) :
    err ≤ 4 * 3^k * ((5:ℝ)/6)^L := by
  have a := weighted_fourth L Q x hq hL hx
  have b := thermal_term L Q hq hL
  apply le_trans he
  rw [show (4:ℝ)*3^k*((5:ℝ)/6)^L = 3^k * (4*((5:ℝ)/6)^L) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem short_chain (L k : ℕ) (h : L ≤ 5*k) :
    (2:ℝ) ≤ 4 * 3^k * ((5:ℝ)/6)^L := by
  have a : (1:ℝ) ≤ (3:ℝ)^k * ((5:ℝ)/6)^(5*k) := by
    rw [pow_mul, ←mul_pow]
    exact one_le_pow₀ (by norm_num)
  have b : ((5:ℝ)/6)^(5*k) ≤ ((5:ℝ)/6)^L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have c := mul_le_mul_of_nonneg_left b (show 0 ≤ (3:ℝ)^k by positivity)
  linarith

end QutritETH
end

/- GapBounds.lean -/
section
/-! Arithmetic part of PC-5220. No claims about the circuit are assumed
as global declarations. Each lemma lists its hypotheses explicitly. -/
open Filter
open scoped Topology

namespace QutritETH

theorem sector_growth (L D : ℕ) (hL : 2 ≤ L)
    (hD : 2 * D = 3 ^ L + 1) : 2 ^ L ≤ D := by
  have aux : ∀ k : ℕ, 2 * 2 ^ (k+2) ≤ 3 ^ (k+2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ + 2 = k + 2 + 1 by omega, pow_succ, pow_succ (3:ℕ)]
      omega
  have e := aux (L-2)
  rw [Nat.sub_add_cancel hL] at e
  omega

theorem tick_deviation (D N t : ℕ) (hN : 4 ≤ N) (hD : 2 * D + 2 = 3 * N)
    (ht : t ≠ 2) :
    (1:ℝ)/4 ≤ |(t : ℝ) * D / (3 * (N:ℝ)) - 1| := by
  have h : 2 * (D:ℝ) + 2 = 3 * (N:ℝ) := by exact_mod_cast hD
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have pos : 0 < 3 * (N:ℝ) := by linarith
  by_cases lo : t ≤ 1
  · have e : (t:ℝ) ≤ 1 := by exact_mod_cast lo
    have small : (t:ℝ) * D / (3 * (N:ℝ)) ≤ 3 / 4 := by
      apply (div_le_iff₀ pos).2
      have ed := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg D : (0:ℝ) ≤ D)
      linarith
    apply le_trans _ (neg_le_abs _)
    linarith
  · have h3 : 3 ≤ t := by omega
    have e : (3:ℝ) ≤ t := by exact_mod_cast h3
    have big : (5:ℝ)/4 ≤ (t:ℝ) * D / (3 * (N:ℝ)) := by
      apply (le_div_iff₀ pos).2
      have ed := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg D : (0:ℝ) ≤ D)
      linarith
    apply le_trans _ (le_abs_self _)
    linarith

theorem gap_count (D N : ℕ) (ticks : Fin D → ℕ) (gap : Fin D → ℝ)
    (hN : 4 ≤ N) (hD : 2 * D + 2 = 3 * N)
    (htwo : 2 * (Finset.univ.filter (fun i => ticks i = 2)).card = N)
    (hgap : ∀ i, gap i = (ticks i : ℝ) * D / (3 * (N:ℝ))) :
    D ≤ 2 * (Finset.univ.filter (fun i => (1:ℝ)/4 ≤ |gap i - 1|)).card := by
  classical
  have sub :
      (Finset.univ.filter (fun i => ticks i ≠ 2)) ⊆
      (Finset.univ.filter (fun i => (1:ℝ)/4 ≤ |gap i - 1|)) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hgap]
    exact tick_deviation D N (ticks i) hN hD (Finset.mem_filter.mp hi).2
  have mono := Finset.card_le_card sub
  have partition := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i : Fin D => ticks i = 2)
  rw [Finset.card_univ, Fintype.card_fin] at partition
  change (Finset.univ.filter (fun i => ticks i = 2)).card +
    (Finset.univ.filter (fun i => ticks i ≠ 2)).card = D at partition
  omega

noncomputable def envelope (k L : ℕ) : ℝ := 4 * 3 ^ k * ((5:ℝ)/6) ^ L

theorem envelope_tendsto (k : ℕ) : Tendsto (envelope k) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => ((5:ℝ)/6)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold envelope
  simpa only [mul_zero] using a.const_mul (4 * (3:ℝ)^k)

end QutritETH
end

/- Uniform.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

abbrev Chain (L : ℕ) := Configuration 3 (Site 1 L)
abbrev Op (L : ℕ) := Operator 3 (Site 1 L)

def Sparse {V K ι : Type} [AddCommGroup V] [Field K] [Fintype ι] [DecidableEq ι]
    (S : WeylSystem V ι) (p : V →+ K) (O : Matrix ι ι ℂ) (k : ℕ) : Prop :=
  ∃ (c : ℂ) (F : Finset V) (a : V → ℂ),
    O - c • (1 : Matrix ι ι ℂ) = ∑ v ∈ F, a v • S.W v ∧
    (∑ v ∈ F, ‖a v‖) ≤ (3:ℝ)^k ∧ ∀ v ∈ F, p v ≠ 0

def Tracks {L : ℕ} (U : Op L) : Prop :=
  ∃ (V K : Type) (_ : AddCommGroup V) (_ : Field K) (_ : Fintype K)
    (S : WeylSystem V (Chain L)) (M : V → V) (p : V →+ K) (σ : K →+* K) (ζ : K),
    (∀ v, Uᴴ * S.W (M v) * U = S.W v) ∧
    orderOf ζ = 3^(L-1)+1 ∧ ζ * σ ζ = 1 ∧ (∀ v, p (M v) = ζ * p v) ∧
    ∀ (k : ℕ) (s : Finset (Site 1 L)) (A : Operator 3 s), s.card ≤ k → 5*k < L →
      let O := embedOperator (Function.Embedding.subtype (· ∈ s)) A
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ≤ 1 → Sparse S p O k

theorem combine {V K ι : Type} [AddCommGroup V] [Field K] [Fintype ι] [DecidableEq ι]
    {D : ℕ} {U P : Matrix ι ι ℂ} (E : OrderedSpectrum U P D)
    (S : WeylSystem V ι) (p : V →+ K) (O : Matrix ι ι ℂ) (k : ℕ)
    (hs : Sparse S p O k) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ v, p v ≠ 0 → ∀ j l, ‖(E.basisᴴ * S.W v * E.basis) j l‖ ≤ r)
    (j l : Fin D) :
    ‖(E.basisᴴ * O * E.basis) j l -
        (if j = l then (P * O).trace / (D:ℂ) else 0)‖ ≤ 2 * (3^k * r) := by
  obtain ⟨c,F,a,eq,ha,hf⟩ := hs
  apply thermal_error E.basis E.orthonormal P O E.spans_sector c (3^k*r) _ j l
  intro i m
  rw [eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right ha hr)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v hv
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (he v (hf v hv) i m) (norm_nonneg _)

theorem uniform_from_tracks {L D : ℕ} {U P : Op L} (E : OrderedSpectrum U P D)
    (hL : 2 ≤ L) (ht : Tracks U) (k : ℕ) :
    UniformETHAtSize P E.basis k (2 * envelope k L) := by
  intro s A hs O hO j l
  by_cases h : L ≤ 5*k
  · have small : ∀ i m, ‖(E.basisᴴ * (O - (0:ℂ) • (1 : Op L)) * E.basis) i m‖ ≤ 1 := by
      simpa only [zero_smul, sub_zero] using unit_entry E.basis E.orthonormal O hO
    apply le_trans (thermal_error E.basis E.orthonormal P O E.spans_sector 0 1 small j l)
    unfold envelope
    linarith [short_chain L k h]
  obtain ⟨V,K,gv,fk,ft,S,M,p,σ,ζ,hm,hn,hζ,hp,hsp⟩ := ht
  let Q : ℕ := 3^(L-1)
  have hpow : 3^L = 3*Q := by
    unfold Q
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
  have hq : Fintype.card (Chain L) = 3*Q := by
    simpa only [Chain, Configuration, Fintype.card_fun, Fintype.card_fin, Site, pow_one] using hpow
  let r : ℝ := 3 * ((5:ℝ)/6)^L
  have he (v) (hv : p v ≠ 0) (i m : Fin D) :
      ‖(E.basisᴴ * S.W v * E.basis) i m‖ ≤ r := by
    have four := orbit_estimate E S M hm p σ ζ Q hq hn hζ hp v hv i m
    exact weighted_fourth L Q _ (by unfold Q; positivity) (by exact_mod_cast hpow) four
  apply le_trans (combine E S p O k (hsp k s A hs (by omega) hO) r
    (by unfold r; positivity) he j l)
  unfold r envelope
  nlinarith [show (0:ℝ) ≤ 3^k * ((5:ℝ)/6)^L by positivity]

end QutritETH
end

/- Tensor.lean -/
section
open PhysicsCommons.FloquetETH Matrix Finset
open scoped Matrix
namespace QutritETH

abbrev QMat := Matrix (Fin 3) (Fin 3) ℂ

variable {I : Type} [Fintype I]

noncomputable def block (A : I → QMat) : Operator 3 I :=
  fun x y => ∏ i, A i (x i) (y i)

variable [DecidableEq I]
theorem block_trace (A : I → QMat) : (block A).trace = ∏ i, (A i).trace := by
  exact (Fintype.prod_sum (κ := fun _ : I => Fin 3) (fun i j => A i j j)).symm

omit [DecidableEq I] in
theorem block_star (A : I → QMat) : (block A)ᴴ = block (fun i => (A i)ᴴ) := by
  ext x y
  simp [block,conjTranspose_apply,star_prod]

omit [DecidableEq I] in
theorem block_smul (A : I → QMat) (z : I → ℂ) :
    block (fun i => z i • A i) = (∏ i, z i) • block A := by
  ext x y
  simp [block,prod_mul_distrib]

theorem block_mul (A B : I → QMat) :
    block A * block B = block (fun i => A i * B i) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [block,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ : I => Fin 3) (fun i j => A i (x i) j * B i j (y i))]
  simp only [prod_mul_distrib]

omit [DecidableEq I] in
theorem block_diagonal (f : I → Fin 3 → ℂ) :
    block (fun i => diagonal (f i)) = diagonal (fun x => ∏ i, f i (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y; simp [block]
  · rw [diagonal_apply_ne _ h]
    have e : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := e
    exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

omit [DecidableEq I] in
theorem block_one : block (fun _ : I => (1:QMat)) = 1 := by
  simpa using block_diagonal (fun _ : I => fun _ => (1:ℂ))

theorem block_unitary (A : I → QMat) (h : ∀ i, (A i)ᴴ * A i = 1) :
    (block A)ᴴ * block A = 1 := by
  rw [block_star,block_mul]
  simp only [h,block_one]

omit [DecidableEq I] in
theorem block_embed (A : I → QMat) (s : Finset I) (h : ∀ i, i ∉ s → A i = 1) :
    embedOperator (Function.Embedding.subtype (· ∈ s))
      (block (fun i : s => A i.val)) = block A := by
  classical
  ext x y
  unfold embedOperator
  split
  next he =>
    have e : ∏ i ∈ s, A i (x i) (y i) = ∏ i, A i (x i) (y i) := by
      apply prod_subset (subset_univ _)
      intro i _ hi
      have out : i ∉ Set.range (Function.Embedding.subtype (· ∈ s)) := by
        rintro ⟨j,rfl⟩
        exact hi j.property
      rw [h i hi,he i out,Matrix.one_apply_eq]
    rw [← prod_attach, ← univ_eq_attach] at e
    exact e
  next he =>
    push Not at he
    obtain ⟨i,hi,hn⟩ := he
    have out : i ∉ s := fun h => hi ⟨⟨i,h⟩,rfl⟩
    symm
    unfold block
    apply prod_eq_zero (mem_univ i)
    rw [h _ out, Matrix.one_apply_ne hn]

noncomputable def flipSign : QMat := diagonal (fun t => (sign2 (parity t) : ℂ))

theorem flip_sector (L : ℕ) :
    block (fun _ : Site 1 L => flipSign) =
      (2:ℂ) • sectorProjector (chargeSector 1 L parity 0) - 1 := by
  unfold flipSign
  rw [block_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sectorProjector,
      diagonal_apply_eq,Matrix.one_apply_eq,chargeSector,mem_filter,mem_univ,true_and]
    rw [← Int.cast_prod, ← sign2_sum univ (fun i => parity (x i))]
    unfold sign2
    split <;> norm_num
  · simp [h,sectorProjector]
end QutritETH
end

/- Raw.lean -/
section
open Matrix Finset
open scoped Matrix
namespace QutritETH

abbrev RawMat := Matrix (ZMod 3) (ZMod 3) ℂ
noncomputable def W0 (v : Digit) : RawMat := fun i j =>
  if i = j + v.1 then chi (v.2 * (j - v.1)) else 0
def symp (v w : Digit) := v.2*w.1 - v.1*w.2

theorem W0_zero : W0 0 = 1 := by
  ext i j
  simp [W0, Matrix.one_apply]

theorem W0_star (v : Digit) : (W0 v)ᴴ = W0 (-v) := by
  ext i j
  rw [conjTranspose_apply]
  by_cases h : j = i + v.1
  · subst j
    have e : -(v.2 * (i-v.1)) = -v.2 * (i+v.1 - -v.1) := by
      linear_combination (v.2*v.1)*three_zero
    simp only [W0,ite_true,Prod.fst_neg,Prod.snd_neg,chi_star,e,add_neg_cancel_right]
  · have hn : i ≠ j + -v.1 := by
      intro e
      apply h
      rw [e,neg_add_cancel_right]
    simp [W0,h,hn]

theorem W0_right (X : RawMat) (v : Digit) (i j : ZMod 3) :
    (X * W0 v) i j = X i (j + v.1) * chi (v.2 * (j-v.1)) := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (j + v.1) (mem_univ _)]
  · simp [W0]
  · intro k _ hk; simp [W0,hk]

theorem W0_left (X : RawMat) (v : Digit) (i j : ZMod 3) :
    (W0 v * X) i j = chi (v.2 * (i-v.1-v.1)) * X (i-v.1) j := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (i-v.1) (mem_univ _)]
  · simp [W0]
  · intro k _ hk
    have hn : i ≠ k + v.1 := by
      intro h
      apply hk
      rw [h,add_sub_cancel_right]
    simp [W0,hn]

theorem W0_prod (v w : Digit) :
    W0 v * W0 w = chi (-symp v w) • W0 (v+w) := by
  ext i j
  rw [W0_right,Matrix.smul_apply,smul_eq_mul]
  have e : v.2 * (j+w.1-v.1) + w.2 * (j-w.1) =
      -symp v w + (v.2+w.2)*(j-(v.1+w.1)) := by
    unfold symp
    linear_combination (v.2*w.1)*three_zero
  simp only [W0,Prod.fst_add,Prod.snd_add,add_assoc j w.1,add_comm w.1 v.1]
  split
  · rw [← chi_add,← chi_add,e]
  · rw [zero_mul,mul_zero]

theorem W0_unit (v : Digit) : (W0 v)ᴴ * W0 v = 1 := by
  have e : symp (-v) v = 0 := by simp [symp,mul_comm]
  rw [W0_star,W0_prod,e,neg_zero,chi_zero,neg_add_cancel,W0_zero,one_smul]

theorem W0_trace (v : Digit) (h : v ≠ 0) : (W0 v).trace = 0 := by
  unfold Matrix.trace
  by_cases hz : v.1 = 0
  · have e : v.2 ≠ 0 := fun he => h (Prod.ext hz he)
    simp only [Matrix.diag_apply,W0,hz,add_zero,sub_zero,ite_true]
    exact char_cancel v.2 e
  · apply sum_eq_zero
    intro i _
    have hn : i ≠ i + v.1 := fun e => hz (add_left_cancel ((add_zero i).trans e)).symm
    simp [W0,hn]

noncomputable def inversion : RawMat := fun i j => if i = -j then 1 else 0

theorem inversion_cov (v : Digit) : inversion * W0 v = W0 (-v) * inversion := by
  ext i j
  rw [W0_right,W0_left]
  have e : i = -(j + v.1) ↔ i - -v.1 = -j := by
    rw [sub_neg_eq_add,←eq_sub_iff_add_eq]
    simp [sub_eq_add_neg,add_comm]
  simp only [inversion,Prod.fst_neg,Prod.snd_neg,← e]
  split
  next h =>
    subst i
    rw [one_mul,mul_one]
    congr 1
    ring
  next => rw [zero_mul,mul_zero]

end QutritETH
end

/- ParityBasis.lean -/
section
open Matrix
open scoped Matrix
namespace QutritETH

noncomputable def b2 : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

theorem b2_sq : b2 * b2 = 1/2 := by
  have h : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold b2
  rw [← pow_two,inv_pow,h,one_div]

theorem b2_star : star b2 = b2 := by simp [b2]

noncomputable def H3 : QMat := !![1, 0, 0; 0, b2, b2; 0, b2,-b2]

theorem H3_star : H3ᴴ = H3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H3,conjTranspose_apply,b2_star]

theorem H3_sq : H3 * H3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_three,H3,Matrix.one_apply,b2_sq]

noncomputable def inv3 : QMat := inversion

theorem inv_basis : flipSign * H3 = H3 * inv3 := by
  have h (i j : Fin 3) : inv3 i j = if i = -j then 1 else 0 := by rfl
  ext i j
  rw [flipSign,diagonal_mul, Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [h,H3,sign2,parity] <;> simp +decide

theorem flip_star : flipSignᴴ = flipSign := by
  rw [flipSign,diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem flip_sq : flipSign * flipSign = 1 := by
  rw [flipSign,diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq, Matrix.one_apply_eq]
    unfold sign2
    split <;> norm_num
  · rw [diagonal_apply_ne _ h,Matrix.one_apply_ne h]

noncomputable def physical (A : QMat) : QMat := H3 * A * H3

theorem physical_mul (A B : QMat) :
    physical A * physical B = physical (A * B) := by
  unfold physical
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H3 H3, H3_sq, Matrix.one_mul]

theorem physical_star (A : QMat) : (physical A)ᴴ = physical Aᴴ := by
  unfold physical
  rw [conjTranspose_mul,conjTranspose_mul,H3_star,Matrix.mul_assoc]

theorem physical_one : physical 1 = 1 := by rw [physical,Matrix.mul_one,H3_sq]

theorem physical_trace (A : QMat) : (physical A).trace = A.trace := by
  rw [physical,trace_mul_cycle,H3_sq, Matrix.one_mul]

theorem physical_flip : physical inv3 = flipSign := by
  rw [physical,←inv_basis,Matrix.mul_assoc,H3_sq,Matrix.mul_one]

end QutritETH
end

/- Coefficients.lean -/
section
open PhysicsCommons.FloquetETH Finset Matrix
open scoped Matrix
namespace QutritETH

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V]

theorem tr_contract (O : Matrix ι ι ℂ) (hO : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ≤ 1) :
    (Oᴴ * O).trace.re ≤ Fintype.card ι := by
  have e (k : ι) : ∑ i, ‖O i k‖^2 ≤ 1 := by
    let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => (1 : Matrix ι ι ℂ) i k)
    have hv : ‖v‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact unit_col (1 : Matrix ι ι ℂ) (by simp) k
    have ha := ((Matrix.toEuclideanCLM (𝕜 := ℂ) O).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hO (norm_nonneg _))
    rw [one_mul] at ha
    have h := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [hv, EuclideanSpace.norm_sq_eq] at h
    unfold v at h
    rw [Matrix.toEuclideanCLM_toLp] at h
    have h' : ∑ i, ‖(O * (1 : Matrix ι ι ℂ)) i k‖^2 ≤ 1 := h
    rwa [Matrix.mul_one] at h'
  unfold Matrix.trace
  rw [Complex.re_sum]
  simp only [Matrix.diag_apply, col_sq, Complex.ofReal_re]
  simpa using Finset.sum_le_sum (s := univ) (fun k _ => e k)

variable (S : WeylSystem V ι)

theorem weyl_orthogonal (v w : V) (h : w ≠ v) :
    ((S.W v)ᴴ * S.W w).trace = 0 := by
  rw [S.adj]
  obtain ⟨z,_,e⟩ := S.prod (-v) w
  have hn : -v + w ≠ 0 := by rwa [add_comm, ← sub_eq_add_neg, sub_ne_zero]
  rw [e,trace_smul,S.traceless _ hn,smul_zero]

theorem extract (hunit : ∀ v, (S.W v)ᴴ * S.W v = 1)
    (F : Finset V) (a : V → ℂ) (v : V) (hv : v ∈ F) :
    ((S.W v)ᴴ * (∑ w ∈ F, a w • S.W w)).trace = a v * (Fintype.card ι : ℂ) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single_of_mem v hv]
  · rw [Matrix.mul_smul,trace_smul,hunit,trace_one,smul_eq_mul]
  · intro w _ h
    rw [Matrix.mul_smul,trace_smul,weyl_orthogonal S v w h,smul_zero]

theorem parseval (hunit : ∀ v, (S.W v)ᴴ * S.W v = 1)
    (F : Finset V) (a : V → ℂ) (O : Matrix ι ι ℂ) (e : O = ∑ v ∈ F, a v • S.W v) :
    (Oᴴ * O).trace.re = (∑ v ∈ F, ‖a v‖^2) * (Fintype.card ι : ℝ) := by
  rw [e, Matrix.conjTranspose_sum, Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, extract S hunit F a v hv,
      smul_eq_mul, ← mul_assoc, mul_comm (star _), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem coeff_l1 [Nonempty ι] (hunit : ∀ v, (S.W v)ᴴ * S.W v = 1)
    (F : Finset V) (a : V → ℂ) (O : Matrix ι ι ℂ) (e : O = ∑ v ∈ F, a v • S.W v)
    (hO : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ≤ 1)
    (k : ℕ) (hk : F.card ≤ 9^k) :
    ∑ v ∈ F, ‖a v‖ ≤ (3:ℝ)^k := by
  have b := tr_contract O hO
  rw [parseval S hunit F a O e] at b
  have q : (∑ v ∈ F, ‖a v‖^2) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < Fintype.card ι by positivity)).mp
    rwa [one_mul]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq F (fun v => ‖a v‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at cs
  have d := mul_le_mul_of_nonneg_right q (show (0:ℝ) ≤ F.card by positivity)
  have e' : (F.card:ℝ) ≤ ((3:ℝ)^k)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
    exact_mod_cast hk
  nlinarith [show (0:ℝ) ≤ 3^k by positivity]

end QutritETH
end

/- LocalExpansion.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH
variable {V K : Type} [AddCommGroup V] [Field K] {L : ℕ}

noncomputable def insertion {I J : Type} (e : I ↪ J) :
    Operator 3 I →ₗ[ℂ] Operator 3 J where
  toFun := embedOperator e
  map_add' A B := by
    ext x y
    simp only [embedOperator, Matrix.add_apply]
    split <;> simp
  map_smul' c A := by
    ext x y
    simp only [embedOperator, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

theorem local_dimension (s : Finset (Site 1 L)) :
    Module.finrank ℂ (Operator 3 s) = 9 ^ s.card := by
  unfold Operator Configuration
  rw [Module.finrank_matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Module.finrank_self, mul_one, ← mul_pow]
  rfl

variable (S : WeylSystem V (Chain L))

theorem weyl_li (hunit : ∀ v, (S.W v)ᴴ * S.W v = 1) (F : Finset V) :
    LinearIndependent ℂ (fun i : F => S.W i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let a := fun v => if h : v ∈ F then g ⟨v,h⟩ else 0
  have h : ∑ v ∈ F, a v • S.W v = 0 := by
    rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
    simpa [a] using hg
  have c := extract S hunit F a i.val i.property
  rw [h, Matrix.mul_zero, trace_zero] at c
  have hn : (Fintype.card (Chain L) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Chain L)).ne'
  have hz := (mul_eq_zero.mp c.symm).resolve_right hn
  simpa [a] using hz

theorem local_span (s : Finset (Site 1 L))
    (hunit : ∀ v, (S.W v)ᴴ * S.W v = 1) (F : Finset V) (hc : F.card = 9^s.card)
    (hl : ∀ v ∈ F, ∃ A : Operator 3 s,
      embedOperator (Function.Embedding.subtype (· ∈ s)) A = S.W v)
    (A : Operator 3 s) :
    ∃ a : V → ℂ, embedOperator (Function.Embedding.subtype (· ∈ s)) A =
      ∑ v ∈ F, a v • S.W v := by
  classical
  let E := insertion (Function.Embedding.subtype (· ∈ s))
  let B := fun i : F => S.W i.val
  have eq : Submodule.span ℂ (Set.range B) = E.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro X ⟨i,rfl⟩
      exact hl i.val i.property
    · rw [finrank_span_eq_card (weyl_li S hunit F), Fintype.card_coe, hc,
          ← local_dimension s]
      exact LinearMap.finrank_range_le E
  have h : E A ∈ Submodule.span ℂ (Set.range B) := eq.symm ▸
    (show E A ∈ E.range from ⟨A,rfl⟩)
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  refine ⟨fun v => if h : v ∈ F then c ⟨v,h⟩ else 0, ?_⟩
  rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
  simp only [dite_eq_left (Subtype.property _), Subtype.coe_eta]
  exact e.symm

theorem sparse_of_local (s : Finset (Site 1 L)) (p : V →+ K) (k : ℕ)
    (hs : s.card ≤ k)
    (hunit : ∀ v, (S.W v)ᴴ * S.W v = 1) (F : Finset V) (hc : F.card = 9^s.card)
    (hl : ∀ v ∈ F, ∃ A : Operator 3 s,
      embedOperator (Function.Embedding.subtype (· ∈ s)) A = S.W v)
    (hz : 0 ∈ F) (hd : ∀ v ∈ F, p v = 0 → v = 0)
    (A : Operator 3 s)
    (hO : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (embedOperator (Function.Embedding.subtype (· ∈ s)) A)‖ ≤ 1) :
    Sparse S p (embedOperator (Function.Embedding.subtype (· ∈ s)) A) k := by
  classical
  obtain ⟨a,e⟩ := local_span S s hunit F hc hl A
  refine ⟨a 0, F.erase 0, a, ?_, ?_, ?_⟩
  · rw [e, ← Finset.sum_erase_add F (fun v => a v • S.W v) hz, S.ident, add_sub_cancel_right]
  · apply le_trans _ (coeff_l1 S hunit F a _ e hO k (by rw [hc]; gcongr))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)
  · intro v hv e
    exact (Finset.mem_erase.mp hv).1 (hd _ (Finset.mem_erase.mp hv).2 e)

end QutritETH
end

/- Grid.lean -/
section
open PhysicsCommons.FloquetETH
open Finset
namespace QutritETH

/-- A common rotation may move the origin inside a gap. The integer lift
    is not reduced modulo the circle. -/
def OnGrid {D : ℕ} (a : Fin D → ℝ) (N : ℕ) : Prop :=
  ∃ (x : Fin D → ℤ) (φ : ℝ) (b : ℤ), (b = 1 ∨ b = 2) ∧
    (∀ i, 3 * (N:ℝ) * a i = (x i : ℝ) + φ) ∧
    (∀ i, x i % 6 = 3 ∨ x i % 3 = b)

theorem only_two_ticks (D N : ℕ) (hN : 4 ≤ N) (hD : 2*D+2 = 3*N)
    (gap : ℝ) (t : ℤ) (he : 3 * (N:ℝ) * gap = (t:ℝ) * D)
    (hs : ¬ (1:ℝ)/4 ≤ |gap - 1|) : t = 2 := by
  have ht : 0 ≤ t := by
    have h1 := (abs_lt.mp (lt_of_not_ge hs)).1
    have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
    have hd : (2:ℝ) * D + 2 = 3 * N := by exact_mod_cast hD
    have hg : 0 < 3 * (N:ℝ) * gap := by
      have : 0 < gap := by linarith
      positivity
    by_contra! h
    have en : (t:ℝ) < 0 := by exact_mod_cast h
    nlinarith
  by_contra h
  have g : gap = (t.toNat:ℝ) * D / (3 * (N:ℝ)) := by
    apply (eq_div_iff (by positivity)).2
    have te : (t.toNat:ℝ) = (t:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht
    rw [mul_comm, te]
    exact he
  apply hs
  rw [g]
  exact tick_deviation D N _ hN hD (by omega)

theorem grid_count {D N : ℕ} (a : Fin D → ℝ)
    (ha : StrictMono a) (hb : ∀ i, 0 ≤ a i ∧ a i < 1)
    (hN : 4 ≤ N) (hD : 2*D+2 = 3*N) (hg : OnGrid a N) :
    N-1 ≤ deviatingGaps a (1/4) := by
  obtain ⟨x,φ,b,hb',hx,hr⟩ := hg
  let z : Fin D := ⟨0, by omega⟩
  have hpos : 0 < 3 * (N:ℝ) := by positivity
  have mono : StrictMono x := by
    intro i j hij
    have e := mul_lt_mul_of_pos_left (ha hij) hpos
    rw [hx, hx] at e
    exact_mod_cast (lt_of_add_lt_add_right e)
  have bound (i : Fin D) : x i - x z < 3 * (N:ℤ) := by
    have e := mul_lt_mul_of_pos_left (show a i < a z + 1 by
      linarith [(hb i).2,(hb z).1]) hpos
    rw [mul_add, mul_one, hx, hx] at e
    have h : (x i:ℝ) - (x z:ℝ) < 3 * (N:ℝ) := by linarith
    exact_mod_cast h
  let good := fun i => (1:ℝ)/4 ≤ |normalizedGap a i - 1|
  have residue (i : Fin D) (hi : ¬ good i) :
      x i % 6 = if b = 1 then 1 else 3 := by
    have step : ∃ j, (x j - x i = 2 ∨ 3 * (N:ℤ) + x j - x i = 2) := by
      by_cases h : i.val + 1 < D
      · let j : Fin D := ⟨i.val + 1,h⟩
        refine ⟨j, Or.inl (only_two_ticks D N hN hD (normalizedGap a i) _ ?_ hi)⟩
        unfold normalizedGap
        rw [dite_eq_left h, Int.cast_sub]
        change 3 * (N:ℝ) * (D * (a j - a i)) = _
        linear_combination (D:ℝ) * (hx j) - (D:ℝ) * (hx i)
      · refine ⟨z, Or.inr (only_two_ticks D N hN hD (normalizedGap a i) _ ?_ hi)⟩
        unfold normalizedGap
        rw [dite_eq_right h]
        push_cast
        change 3 * (N:ℝ) * (D * (1 + a z - a i)) = _
        linear_combination (D:ℝ) * (hx z) - (D:ℝ) * (hx i)
    obtain ⟨j, hj⟩ := step
    have hi' := hr i
    have hj' := hr j
    split <;> omega
  let f := fun i => (x i - x z).toNat / 6
  have low (i : Fin D) : x z ≤ x i := mono.monotone (show z ≤ i from Nat.zero_le i.val)
  have card : (univ.filter (fun i => ¬ good i)).card ≤ (range (N/2)).card := by
    apply card_le_card_of_injOn f
    · intro i _
      apply mem_range.mpr
      unfold f
      have := bound i
      omega
    · intro i hi j hj e
      have h1 := residue i (mem_filter.mp hi).2
      have h2 := residue j (mem_filter.mp hj).2
      have h3 := low i
      have h4 := low j
      apply mono.injective
      unfold f at e
      omega
  rw [card_range] at card
  have part := card_filter_add_card_filter_not (s := univ) (p := good)
  rw [card_univ, Fintype.card_fin] at part
  change N - 1 ≤ (univ.filter good).card
  omega

end QutritETH
end

/- Reduction.lean -/
section
open PhysicsCommons.FloquetETH
open scoped Topology
namespace QutritETH

noncomputable def period (F : LocalCircuitFamily 1 3) (L : ℕ) : Op L :=
  floquetOperator F.gates (F.circuit L)
def dim (L : ℕ) := (chargeSector 1 L parity 0).card
def proj (L : ℕ) (s : ZMod 2) : Op L :=
  sectorProjector (chargeSector 1 L parity s)

def SpectralGrid (F : LocalCircuitFamily 1 3) : Prop :=
  ∀ L, 2 ≤ L → ∃ E : OrderedSpectrum (period F L) (proj L 0) (dim L),
    OnGrid E.angles (3^(L-1)+1)

theorem reduction (F : LocalCircuitFamily 1 3)
    (hcharge : ∀ L s, Commute (period F L) (proj L s))
    (hgrid : SpectralGrid F)
    (horbit : ∀ L, 2 ≤ L → Tracks (period F L)) :
    HasNonclockStrongETH F parity 0 := by
  unfold SpectralGrid at hgrid
  choose E he using hgrid
  refine ⟨hcharge, 2, 2, 1/4, 1/2, by norm_num, by norm_num, by norm_num, by norm_num,
    E, ?_, ?_⟩
  · intro L hL
    have hd : 2 * dim L = 3^L + 1 := even_card L
    constructor
    · rw [chain_card]
      exact_mod_cast sector_growth L (dim L) hL hd
    · have hpow : 3^L = 3 * (3:ℕ)^(L-1) := by
        conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
      have hN : 4 ≤ 3^(L-1)+1 := by
        have : (3:ℕ)^1 ≤ 3^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have count := grid_count _ (E L hL).angle_order (E L hL).angle_bounds hN
        (by omega) (he L hL)
      have d : dim L ≤ 2 * deviatingGaps (E L hL).angles (1/4) := by omega
      have er : (dim L:ℝ) ≤ 2 * (deviatingGaps (E L hL).angles (1/4):ℝ) := by exact_mod_cast d
      change (1:ℝ)/2 * (dim L:ℝ) ≤ (deviatingGaps (E L hL).angles (1/4):ℝ)
      linarith
  · intro k
    refine ⟨fun L => 2 * envelope k L, ?_, ?_⟩
    · simpa only [mul_zero] using (envelope_tendsto k).const_mul (2:ℝ)
    · intro L hL
      exact ⟨by unfold envelope; positivity, uniform_from_tracks (E L hL) hL (horbit L hL) k⟩

theorem conditional_solution (F : LocalCircuitFamily 1 3)
    (hcharge : ∀ L s, Commute (period F L) (proj L s))
    (hgrid : SpectralGrid F)
    (horbit : ∀ L, 2 ≤ L → Tracks (period F L)) :
    ∃ (d q m : ℕ) (family : LocalCircuitFamily d q) (charge : Fin q → ZMod m) (z : ZMod m),
      0 < d ∧ 2 ≤ q ∧ 2 ≤ m ∧ (∃ a b, charge a ≠ charge b) ∧
        HasNonclockStrongETH family charge z :=
  ⟨1,3,2,F,parity,0,by decide,by decide,by decide,parity_nonconstant,
    reduction F hcharge hgrid horbit⟩

end QutritETH
end

/- Charge.lean -/
section
open PhysicsCommons.FloquetETH Finset Matrix
namespace QutritETH

def Preserves {I : Type} [Fintype I] (A : Operator 3 I) : Prop :=
  ∀ x y, A x y ≠ 0 → (∑ i, parity (x i)) = ∑ i, parity (y i)

theorem embed_preserves {I J : Type} [Fintype I] [Fintype J] (e : I ↪ J)
    (A : Operator 3 I) (h : Preserves A) :
    Preserves (embedOperator e A) := by
  classical
  intro x y hxy
  unfold embedOperator at hxy
  split at hxy
  next he =>
    have ha := h _ _ hxy
    let f := fun i => parity (x i) - parity (y i)
    have aux : ∑ i ∈ univ.image e, f i = ∑ i, f i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have out : i ∉ Set.range e := by
        rintro ⟨a,rfl⟩
        exact hi (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
      simp [f,he i out]
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    change ∑ i, f i = 0
    rw [← aux, sum_image e.injective.injOn]
    unfold f
    rw [sum_sub_distrib,ha,sub_self]
  next => exact False.elim (hxy rfl)

theorem preserves_commutes {L : ℕ} (A : Op L) (h : Preserves A) (s : ZMod 2) :
    Commute A (proj L s) := by
  change A * proj L s = proj L s * A
  ext x y
  unfold proj sectorProjector
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hz : A x y = 0
  · rw [hz, zero_mul, mul_zero]
  · simp only [chargeSector, mem_filter, mem_univ, true_and, h x y hz, mul_comm]

theorem gate_charge (F : LocalCircuitFamily 1 3)
    (h : ∀ g, Preserves (F.gates g)) (L : ℕ) (s : ZMod 2) :
    Commute (period F L) (proj L s) := by
  unfold period floquetOperator
  apply Commute.list_prod_left
  intro X hx
  obtain ⟨layer,_,rfl⟩ := List.mem_map.mp hx
  apply Commute.list_prod_left
  intro Y hy
  obtain ⟨gate,_,rfl⟩ := List.mem_map.mp hy
  exact preserves_commutes _ (embed_preserves gate.sites _ (h gate.label)) s

end QutritETH
end

/- Structure.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

variable {L : ℕ} {U : Op L}

def LabelDynamics (U : Op L) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K)
    (S : WeylSystem (Labels L) (Chain L)) (A B : Labels L → Labels L)
    (p : Labels L →+ K) (σ : K →+* K) (ζ : K),
    (∀ v, (S.W v)ᴴ * S.W v = 1) ∧
    (∀ (s : Finset (Site 1 L)) (v : Labels L), supp v ⊆ s →
      ∃ X : Operator 3 s, embedOperator (Function.Embedding.subtype (· ∈ s)) X = S.W v) ∧
    (∀ v, Uᴴ * S.W (B (A v)) * U = S.W v) ∧
    Doubles A ∧ Doubles B ∧
    (∀ v, B (A v) = v → v ≠ 0 → ∀ i, v i ≠ 0) ∧
    (∀ v, p v = 0 → B (A (B (A v) - v)) = B (A v) - v) ∧
    orderOf ζ = 3^(L-1)+1 ∧ ζ * σ ζ = 1 ∧ (∀ v, p (B (A v)) = ζ * p v)

theorem tracks_of_dynamics (h : LabelDynamics U) : Tracks U := by
  obtain ⟨K,fk,tk,S,A,B,p,σ,ζ,hu,hl,hm,ha,hb,hf,hk,hn,hζ,hp⟩ := h
  refine ⟨Labels L,K,inferInstance,fk,tk,S,B ∘ A,p,σ,ζ,hm,hn,hζ,hp,?_⟩
  intro k s X hs hL O hO
  apply sparse_of_local S s p k hs hu (localSet s) (local_card s) _
    (zero_local s) (local_detect A B ha hb hf p hk s (by omega)) X hO
  intro v hv
  exact hl s v ((mem_localSet s v).mp hv)

theorem structural_reduction (F : LocalCircuitFamily 1 3)
    (hg : ∀ g, Preserves (F.gates g))
    (hd : ∀ L, 2 ≤ L → LabelDynamics (period F L))
    (hs : SpectralGrid F) :
    HasNonclockStrongETH F parity 0 :=
  reduction F (gate_charge F hg) hs (fun L hL => tracks_of_dynamics (hd L hL))

end QutritETH
end

/- ChainWeyl.lean -/
section
open PhysicsCommons.FloquetETH Matrix Finset
open scoped Matrix
namespace QutritETH

noncomputable def coordW (v : Digit) : QMat := W0 v
noncomputable def siteW (v : Digit) : QMat := physical (coordW v)

theorem siteW_mul (v w : Digit) :
    siteW v * siteW w = chi (-symp v w) • siteW (v+w) := by
  unfold siteW
  rw [physical_mul]
  have e : coordW v * coordW w = chi (-symp v w) • coordW (v+w) := W0_prod v w
  rw [e,physical,physical,Matrix.mul_smul,Matrix.smul_mul]

theorem siteW_zero : siteW 0 = 1 := by
  have e : coordW 0 = 1 := W0_zero
  rw [siteW,e,physical_one]

theorem siteW_star (v : Digit) : (siteW v)ᴴ = siteW (-v) := by
  have e : (coordW v)ᴴ = coordW (-v) := W0_star v
  rw [siteW,physical_star,e]; rfl

theorem siteW_flip (v : Digit) : flipSignᴴ * siteW v * flipSign = siteW (-v) := by
  have e : inv3 * coordW v = coordW (-v) * inv3 := inversion_cov v
  have f : flipSign * siteW v = siteW (-v) * flipSign := by
    rw [←physical_flip,siteW,siteW,physical_mul,physical_mul,e]
  rw [flip_star,f,Matrix.mul_assoc,flip_sq,Matrix.mul_one]

noncomputable def chainW {L : ℕ} (v : Labels L) : Op L :=
  block (fun i => siteW (v i))

variable {L : ℕ}

theorem chainW_zero : chainW (0 : Labels L) = 1 := by
  simp only [chainW,Pi.zero_apply,siteW_zero,block_one]

theorem chainW_star (v : Labels L) : (chainW v)ᴴ = chainW (-v) := by
  simp only [chainW,block_star,siteW_star,Pi.neg_apply]

theorem chainW_prod (v w : Labels L) :
    chainW v * chainW w = chi (-bracket v w) • chainW (v+w) := by
  unfold chainW
  rw [block_mul]
  simp only [siteW_mul]
  rw [block_smul]
  unfold bracket
  rw [← sum_neg_distrib,chi_sum]
  rfl

theorem chainW_trace (v : Labels L) (hv : v ≠ 0) : (chainW v).trace = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  rw [chainW, block_trace]
  apply prod_eq_zero (mem_univ i)
  rw [siteW,physical_trace]
  exact W0_trace (v i) hi

noncomputable def qWeyl (L : ℕ) : WeylSystem (Labels L) (Chain L) where
  W := chainW
  ident := chainW_zero
  adj := chainW_star
  prod v w := ⟨_,chi_norm _,chainW_prod v w⟩
  traceless := chainW_trace

theorem bracket_self (v : Labels L) : bracket v v = 0 := by simp [bracket,mul_comm]

theorem chainW_unit (v : Labels L) : (chainW v)ᴴ * chainW v = 1 := by
  rw [chainW_star,chainW_prod,bracket_neg,bracket_self,neg_zero,neg_zero,
    chi_zero,one_smul,neg_add_cancel,chainW_zero]

theorem chainW_double (v : Labels L) : chainW v * chainW v = chainW (-v) := by
  have e : v+v = -v := by
    have d : ∀ x : Digit, x+x = -x := by decide
    funext i
    exact d (v i)
  rw [chainW_prod,bracket_self,neg_zero,chi_zero,one_smul,e]

theorem chainW_local (s : Finset (Site 1 L)) (v : Labels L) (h : supp v ⊆ s) :
    ∃ X : Operator 3 s, embedOperator (Function.Embedding.subtype (· ∈ s)) X = chainW v := by
  refine ⟨_,block_embed (fun i => siteW (v i)) s ?_⟩
  intro i hi
  have e : v i = 0 := by
    by_contra hn
    exact hi (h (mem_filter.mpr ⟨mem_univ _,hn⟩))
  rw [e,siteW_zero]

noncomputable def parityR (L : ℕ) : Op L := block (fun _ => flipSign)
theorem parityR_unit (L : ℕ) : (parityR L)ᴴ * parityR L = 1 :=
  block_unitary _ (fun _ => by rw [flip_star,flip_sq])

theorem parityR_flip (v : Labels L) :
    (parityR L)ᴴ * chainW v * parityR L = chainW (-v) := by
  simp only [parityR,chainW,block_star,block_mul,siteW_flip,Pi.neg_apply]
end QutritETH
end

/- EndGate.lean -/
section
open Matrix Finset
open scoped Matrix
namespace QutritETH

noncomputable def b3 : ℂ := (↑(Real.sqrt 3) : ℂ)⁻¹

theorem b3_sq : b3 * b3 = 1/3 := by
  have h : (↑(Real.sqrt 3) : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold b3
  rw [←pow_two,inv_pow,h,one_div]

theorem b3_star : star b3 = b3 := by simp [b3]

noncomputable def rawEnd (a : ZMod 3) : RawMat := fun i j => b3 * chi (i*j - a*i^2)

def endMap (a : ZMod 3) (v : Digit) : Digit := (-v.2, v.1-a*v.2)

theorem rawEnd_unit (a : ZMod 3) : (rawEnd a)ᴴ * rawEnd a = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have aux (k : ZMod 3) :
      (rawEnd a)ᴴ i k * rawEnd a k j = (1/3:ℂ) * chi ((j-i)*k) := by
    rw [conjTranspose_apply]
    unfold rawEnd
    rw [star_mul,chi_star,b3_star]
    have e : -(k*i-a*k^2)+(k*j-a*k^2) = (j-i)*k := by ring
    rw [mul_comm (chi _),mul_mul_mul_comm,b3_sq,← chi_add,e]
  simp_rw [aux]
  rw [← Finset.mul_sum]
  by_cases h : i = j
  · subst j
    simp [ZMod.card]
  · rw [char_cancel (j-i) (sub_ne_zero.mpr (Ne.symm h)),mul_zero,Matrix.one_apply_ne h]

theorem rawEnd_cov (a : ZMod 3) (v : Digit) :
    rawEnd a * W0 v = W0 (endMap a v) * rawEnd a := by
  ext i j
  rw [W0_right,W0_left]
  simp only [rawEnd,endMap,sub_neg_eq_add]
  rw [mul_assoc,mul_left_comm (chi _),←chi_add,←chi_add]
  congr 2
  linear_combination (v.2 * (a*(i+v.2)-v.1))*three_zero

theorem rawEnd_inv (a : ZMod 3) : rawEnd a * inversion = inversion * rawEnd a := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply, sum_eq_single_of_mem (-j) (mem_univ _),
    sum_eq_single_of_mem (-i) (mem_univ _)]
  · simp [rawEnd,inversion]
  · intro k _ h
    have e : i ≠ -k := fun he => h (by rw [he,neg_neg])
    simp [inversion,e]
  · intro k _ h; simp [inversion,h]

noncomputable def coordEnd (a : ZMod 3) : QMat := rawEnd a
noncomputable def endpoint (a : ZMod 3) := physical (coordEnd a)

theorem endpoint_unit (a : ZMod 3) : (endpoint a)ᴴ * endpoint a = 1 := by
  have e : (coordEnd a)ᴴ * coordEnd a = 1 := rawEnd_unit a
  rw [endpoint,physical_star,physical_mul,e,physical_one]

theorem endpoint_cov (a : ZMod 3) (v : Digit) :
    endpoint a * siteW v = siteW (endMap a v) * endpoint a := by
  have e : coordEnd a * coordW v = coordW (endMap a v) * coordEnd a := rawEnd_cov a v
  rw [endpoint,siteW,siteW,physical_mul,physical_mul,e]

theorem endpoint_inv (a : ZMod 3) : endpoint a * flipSign = flipSign * endpoint a := by
  have e : coordEnd a * inv3 = inv3 * coordEnd a := rawEnd_inv a
  rw [endpoint,← physical_flip,physical_mul,physical_mul,e]
end QutritETH
end

/- Algebraic.lean -/
section
open PhysicsCommons.FloquetETH Matrix Finset
namespace QutritETH

def AlgMat {I : Type} (A : Matrix I I ℂ) := ∀ x y, IsAlgebraic ℚ (A x y)

theorem alg_sum {I : Type} (s : Finset I) (f : I → ℂ) (h : ∀ i, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact isAlgebraic_zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

theorem alg_prod {I : Type} (s : Finset I) (f : I → ℂ) (h : ∀ i, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact isAlgebraic_one
  | @insert i s hi ih => rw [prod_insert hi]; exact (h i).mul ih

theorem AlgMat.mul {I : Type} [Fintype I] {A B : Matrix I I ℂ} (ha : AlgMat A) (hb : AlgMat B) :
    AlgMat (A * B) := by
  intro x y
  rw [Matrix.mul_apply]
  exact alg_sum _ _ fun i => (ha x i).mul (hb i y)

theorem alg_block {I : Type} [Fintype I] (A : I → QMat) (h : ∀ i, AlgMat (A i)) :
    AlgMat (block A) := fun x y => alg_prod _ _ (fun i => h i (x i) (y i))

theorem alg_H3 : AlgMat H3 := by
  have hb : IsAlgebraic ℚ b2 := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [pow_two,b2_sq,one_div]
    exact IsAlgebraic.inv (by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2))
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [H3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Fin.reduceFinMk, Matrix.of_apply] <;>
    first | exact hb | exact hb.neg | exact isAlgebraic_zero | exact isAlgebraic_one

theorem alg_endpoint (a : ZMod 3) : AlgMat (endpoint a) := by
  have hb : IsAlgebraic ℚ b3 := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [pow_two,b3_sq,one_div]
    exact IsAlgebraic.inv (by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 3))
  have hr : IsAlgebraic ℚ root3 := by
    apply IsAlgebraic.of_pow (by decide : 0 < 3)
    rw [root3_primitive.pow_eq_one]
    exact isAlgebraic_one
  have he : AlgMat (coordEnd a) := by
    intro i j
    change IsAlgebraic ℚ (rawEnd a i j)
    unfold rawEnd chi
    exact hb.mul (hr.pow _)
  exact (alg_H3.mul he).mul alg_H3

theorem from_inversion {I : Type} [Fintype I] [DecidableEq I] (A : Operator 3 I)
    (h : A * block (fun _ => flipSign) = block (fun _ => flipSign) * A) : Preserves A := by
  intro x y hn
  have e := congrFun (congrFun h x) y
  unfold flipSign at e
  rw [block_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (A x y),
    ← Int.cast_prod, ← Int.cast_prod, ← sign2_sum univ (fun i => parity (x i)),
    ← sign2_sum univ (fun i => parity (y i))] at e
  have f := mul_right_cancel₀ hn e.symm
  have hs : ∀ a b, sign2 a = sign2 b → a = b := by decide
  exact hs _ _ (Int.cast_injective (α := ℂ) f)
end QutritETH
end

/- RawPair.lean -/
section
open Matrix Finset PhysicsCommons.FloquetETH
open scoped Matrix
namespace QutritETH

abbrev PairIndex := Fin 2 → ZMod 3
abbrev PairOp := Matrix PairIndex PairIndex ℂ

def move2 (a : ZMod 3) (x : PairIndex) : PairIndex := ![x 1,x 0+a*x 1]

theorem move2_bij (a : ZMod 3) : Function.Bijective (move2 a) := by
  have h : Function.LeftInverse (fun x : PairIndex => ![x 1-a*x 0,x 0]) (move2 a) := by
    intro x
    funext i; fin_cases i <;> simp [move2]
  exact Finite.injective_iff_bijective.mp h.injective

noncomputable def pair0 (a : ZMod 3) : PairOp := fun x y => if x = move2 a y then 1 else 0

theorem pair0_unit (a : ZMod 3) : (pair0 a)ᴴ * pair0 a = 1 := by
  ext x y
  rw [Matrix.mul_apply,sum_eq_single_of_mem (move2 a y) (mem_univ _)]
  · simp [pair0,Matrix.one_apply,(move2_bij a).1.eq_iff,eq_comm]
  · intro i _ hi; simp [pair0,hi]

theorem pair0_intertwine (a : ZMod 3) (X Y : PairOp)
    (h : ∀ x y, X x y = Y (move2 a x) (move2 a y)) :
    pair0 a * X = Y * pair0 a := by
  ext i y
  obtain ⟨x,rfl⟩ := (move2_bij a).2 i
  rw [Matrix.mul_apply,Matrix.mul_apply,sum_eq_single_of_mem x (mem_univ _),
      sum_eq_single_of_mem (move2 a y) (mem_univ _)]
  · simp [pair0,h x y]
  · intro j _ hj; simp [pair0,hj]
  · intro j _ hj; simp [pair0,(move2_bij a).1.eq_iff, Ne.symm hj]

def pairAction (a : ZMod 3) (v : Fin 2 → Digit) : Fin 2 → Digit :=
  ![((v 1).1,(v 1).2-a*(v 0).2), ((v 0).1+a*(v 1).1,(v 0).2)]

noncomputable def pairW (v : Fin 2 → Digit) : PairOp :=
  fun i j => W0 (v 0) (i 0) (j 0) * W0 (v 1) (i 1) (j 1)

theorem pair0_cov (a : ZMod 3) (v : Fin 2 → Digit) :
    pair0 a * pairW v = pairW (pairAction a v) * pair0 a := by
  apply pair0_intertwine
  intro x y
  simp only [pairW,W0,pairAction,move2,Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases h1 : x 1 = y 1 + (v 1).1
  · have h0 : x 0 + a * x 1 = y 0 + a * y 1 + ((v 0).1 + a * (v 1).1) ↔
        x 0 = y 0 + (v 0).1 := by
      rw [h1]
      constructor <;> intro h <;> linear_combination h
    simp only [h0]
    simp [h1]
    split
    · rw [←chi_add,←chi_add]
      congr 1
      ring
    · rfl
  · simp [h1]

noncomputable def pairInv : PairOp :=
  fun x y => inversion (x 0) (y 0) * inversion (x 1) (y 1)
theorem pair0_inv (a : ZMod 3) : pair0 a * pairInv = pairInv * pair0 a := by
  apply pair0_intertwine
  intro x y
  simp only [pairInv,inversion,move2,Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases h1 : x 1 = -y 1
  · have h0 : x 0 + a*x 1 = -(y 0+a*y 1) ↔ x 0 = -y 0 := by
      rw [h1,mul_neg,neg_add,add_left_inj]
    simp only [h0]
    simp [h1]
  · simp [h1]
end QutritETH
end

/- PairGate.lean -/
section
open PhysicsCommons.FloquetETH Matrix Finset
open scoped Matrix
namespace QutritETH

abbrev TwoOp := Operator 3 (Fin 2)
noncomputable def basis2 : TwoOp := block (fun _ => H3)
noncomputable def perm2 (a : ZMod 3) : TwoOp := pair0 a
noncomputable def phys2 (A : TwoOp) : TwoOp := basis2 * A * basis2
noncomputable def pairGate (a : ZMod 3) : TwoOp := phys2 (perm2 a)

theorem basis2_sq : basis2 * basis2 = 1 := by
  simp only [basis2,block_mul,H3_sq,block_one]

theorem basis2_star : basis2ᴴ = basis2 := by
  simp only [basis2,block_star,H3_star]

theorem phys2_mul (X Y : TwoOp) : phys2 X * phys2 Y = phys2 (X * Y) := by
  unfold phys2
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc basis2 basis2,basis2_sq,Matrix.one_mul]

theorem phys2_star (X : TwoOp) : (phys2 X)ᴴ = phys2 Xᴴ := by
  rw [phys2,phys2,conjTranspose_mul,conjTranspose_mul,basis2_star,Matrix.mul_assoc]

theorem pair_unit (a : ZMod 3) : (pairGate a)ᴴ * pairGate a = 1 := by
  have e : (perm2 a)ᴴ * perm2 a = 1 := pair0_unit a
  rw [pairGate,phys2_star,phys2_mul,e,phys2,Matrix.mul_one,basis2_sq]

theorem phys2_block (A : Fin 2 → QMat) :
    phys2 (block A) = block (fun i => physical (A i)) := by
  rw [phys2,basis2,block_mul,block_mul]
  rfl

noncomputable def coordPair (v : Fin 2 → Digit) : TwoOp := pairW v
noncomputable def coordFlip2 : TwoOp := pairInv

theorem coordPair_eq (v : Fin 2 → Digit) : coordPair v = block (fun i => coordW (v i)) := by
  ext x y
  rw [block,Fin.prod_univ_two]
  rfl

theorem coordFlip_eq : coordFlip2 = block (fun _ => inv3) := by
  ext x y
  rw [block,Fin.prod_univ_two]
  rfl

theorem pair_cov (a : ZMod 3) (v : Fin 2 → Digit) :
    pairGate a * block (fun i => siteW (v i)) =
      block (fun i => siteW (pairAction a v i)) * pairGate a := by
  have e : perm2 a * coordPair v = coordPair (pairAction a v) * perm2 a := pair0_cov a v
  have g := congrArg phys2 e
  rw [←phys2_mul,←phys2_mul,coordPair_eq,coordPair_eq,phys2_block,phys2_block] at g
  exact g

theorem pair_inv (a : ZMod 3) :
    pairGate a * block (fun _ => flipSign) = block (fun _ => flipSign) * pairGate a := by
  have e : perm2 a * coordFlip2 = coordFlip2 * perm2 a := pair0_inv a
  have g := congrArg phys2 e
  rw [←phys2_mul,←phys2_mul,coordFlip_eq,phys2_block,physical_flip] at g
  exact g
end QutritETH
end

/- Centralizer.lean -/
section
open PhysicsCommons.FloquetETH Matrix Finset
open scoped Matrix
namespace QutritETH

variable {L : ℕ}
variable (S : WeylSystem (Labels L) (Chain L))

theorem global_span (hu : ∀ v, (S.W v)ᴴ * S.W v = 1) (X : Op L) :
    ∃ a : Labels L → ℂ, X = ∑ v, a v • S.W v := by
  let F := (univ : Finset (Labels L))
  have e : Fintype.card F = Module.finrank ℂ (Op L) := by
    unfold F Op Operator Configuration Labels Digit
    simp only [Fintype.card_coe,card_univ,Module.finrank_matrix,Module.finrank_self,mul_one,
      Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_fin]
    rw [mul_pow]
  let _ : Nonempty ↥F := ⟨⟨0,mem_univ _⟩⟩
  have h := (weyl_li S hu F).span_eq_top_of_card_eq_finrank e
  have hx : X ∈ Submodule.span ℂ (Set.range fun i : F => S.W i.val) := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  refine ⟨fun i => g ⟨i,mem_univ _⟩, ?_⟩
  rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
  exact hg.symm

theorem trace_transport {ι : Type} [Fintype ι] [DecidableEq ι]
    (A X Y : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hAX : A * X = X * A) :
    ((Aᴴ * Y * A) * X).trace = (Y * X).trace := by
  have right : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  calc
    _ = (Aᴴ * (Y * (A * X))).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᴴ * (Y * (X * A))).trace := by rw [hAX]
    _ = (Y * X * A * Aᴴ).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc (Y * X), right, Matrix.mul_one]

theorem forbidden_label {A X : Op L} {v : Labels L} {c : ℂ}
    (hA : Aᴴ * A = 1) (hAX : A * X = X * A)
    (hc : c ≠ 1) (h : Aᴴ * (S.W v)ᴴ * A = c • (S.W v)ᴴ) :
    ((S.W v)ᴴ * X).trace = 0 := by
  have e := trace_transport A X (S.W v)ᴴ hA hAX
  rw [h,Matrix.smul_mul,trace_smul,smul_eq_mul] at e
  by_contra hn
  exact hc (mul_right_cancel₀ hn (e.trans (one_mul _).symm))

theorem drop_labels (hu : ∀ v, (S.W v)ᴴ * S.W v = 1)
    (X : Op L) (F : Finset (Labels L))
    (h : ∀ v, v ∉ F → ∃ (A : Op L) (c : ℂ),
      Aᴴ * A = 1 ∧ A * X = X * A ∧ c ≠ 1 ∧ Aᴴ * (S.W v)ᴴ * A = c • (S.W v)ᴴ) :
    ∃ a : Labels L → ℂ, X = ∑ v ∈ F, a v • S.W v := by
  obtain ⟨a,ha⟩ := global_span S hu X
  refine ⟨a,ha.trans (Finset.sum_subset (subset_univ F) ?_).symm⟩
  intro v _ hv
  obtain ⟨A,c,hA,hAX,hc,e⟩ := h v hv
  have b := forbidden_label S hA hAX hc e
  rw [ha,extract S hu univ a v (mem_univ _)] at b
  have hn : (Fintype.card (Chain L):ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Chain L)).ne'
  rw [(mul_eq_zero.mp b).resolve_right hn,zero_smul]

end QutritETH
end

/- TwoPowers.lean -/
section
open PhysicsCommons.FloquetETH Finset
namespace QutritETH

noncomputable def turn (x : ℝ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x:ℂ))

theorem equal_power {x y : ℝ} {n : ℕ} (he : turn x ^ n = turn y ^ n) :
    ∃ z : ℤ, (n:ℝ) * (x-y) = z := by
  unfold turn at he
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨z,hz⟩ := he
  refine ⟨z, Complex.ofReal_injective ?_⟩
  apply mul_left_cancel₀ (show 2 * (Real.pi : ℂ) * Complex.I ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  push_cast
  linear_combination hz

theorem wrap_gap {D : ℕ} (a : Fin D → ℝ) (i : Fin D) :
    ∃ w : ℤ, normalizedGap a i = D * (a (finRotate D i) - a i + (w:ℝ)) := by
  unfold normalizedGap
  let _ : NeZero D := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  rw [finRotate_apply]
  split
  next h =>
    have e : i + 1 = (⟨i.val+1,h⟩ : Fin D) := Fin.ext (Fin.val_add_one_of_lt' h)
    exact ⟨0,by rw [e,Int.cast_zero,add_zero]⟩
  next h =>
    have e : i + 1 = (⟨0,Nat.zero_lt_of_lt i.isLt⟩ : Fin D) := by
      cases D with
      | zero => exact Fin.elim0 i
      | succ n =>
        have el : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        apply Fin.ext
        rw [Fin.val_add_one,ite_eq_left el]
    refine ⟨1,?_⟩
    rw [e,Int.cast_one]
    ring

theorem two_power_gaps {D N : ℕ} (a : Fin D → ℝ)
    (hN : 4 ≤ N) (hD : 2*D+2 = 3*N)
    (he : ∀ i j, turn (a i) ^ (3*N) = turn (a j) ^ (3*N))
    (ht : ∀ i j k, turn (a i)^N = turn (a j)^N ∨
      turn (a j)^N = turn (a k)^N ∨ turn (a i)^N = turn (a k)^N) :
    D ≤ 2 * deviatingGaps a (1/4) := by
  let R := finRotate D
  let g := fun i => (1:ℝ)/4 ≤ |normalizedGap a i - 1|
  have step (i : Fin D) (hi : ¬ g i) : ∃ z : ℤ,
      3*(N:ℝ)*(a (R i)-a i) = 2+3*z := by
    obtain ⟨w,hw⟩ := wrap_gap a i
    obtain ⟨t,heq⟩ := equal_power (he (R i) i)
    push_cast at heq
    have e : t+3*(N:ℤ)*w = 2 := by
      refine only_two_ticks D N hN hD (normalizedGap a i) _ ?_ hi
      rw [hw]
      push_cast
      change 3*(N:ℝ)*(D*(a (R i)-a i+w)) = _
      linear_combination (D:ℝ)*heq
    refine ⟨-(N:ℤ)*w,?_⟩
    rw [heq]
    have c : (t:ℝ)+3*(N:ℝ)*w = 2 := by exact_mod_cast e
    push_cast
    linarith
  have nextGood (i : Fin D) (hi : ¬ g i) : g (R i) := by
    by_contra hj
    obtain ⟨x,hx⟩ := step i hi
    obtain ⟨y,hy⟩ := step (R i) hj
    rcases ht (R (R i)) (R i) i with h | h | h
    · obtain ⟨z,hz⟩ := equal_power h
      have eq : 3*(z:ℝ) = 2+3*y := by linarith only [hy,hz]
      have : 3*z = 2+3*y := by exact_mod_cast eq
      omega
    · obtain ⟨z,hz⟩ := equal_power h
      have eq : 3*(z:ℝ) = 2+3*x := by linarith only [hx,hz]
      have : 3*z = 2+3*x := by exact_mod_cast eq
      omega
    · obtain ⟨z,hz⟩ := equal_power h
      have eq : 3*(z:ℝ) = 4+3*(x+y) := by linarith only [hx,hy,hz]
      have : 3*z = 4+3*(x+y) := by exact_mod_cast eq
      omega
  have card : (univ.filter (fun i => ¬g i)).card ≤ (univ.filter g).card :=
    card_le_card_of_injOn R (fun i hi => mem_filter.mpr
      ⟨mem_univ _,nextGood i (mem_filter.mp hi).2⟩) R.injective.injOn
  have part := card_filter_add_card_filter_not (s := univ) (p := g)
  rw [card_univ,Fintype.card_fin] at part
  change D ≤ 2*(univ.filter g).card
  omega
end QutritETH
end

/- Propagation.lean -/
section
open PhysicsCommons.FloquetETH Finset
namespace QutritETH

variable {L : ℕ}
theorem doubles_of_matching (A : Labels L → Labels L) (partner : Site 1 L → Site 1 L)
    (h : ∀ v, supp (A v) ⊆ supp v ∪ (supp v).image partner) : Doubles A := by
  intro v
  have e := (card_le_card (h v)).trans (card_union_le _ _)
  have c : ((supp v).image partner).card ≤ (supp v).card := card_image_le
  unfold wt
  omega

structure Cut (L : ℕ) (v : Labels L) where
  plusX : ℕ → ZMod 3
  minusX : ℕ → ZMod 3
  plusZ : ℕ → ZMod 3
  minusZ : ℕ → ZMod 3
  a : ℕ → ZMod 3
  left : plusX 0 = minusX 0
  edge : ∀ i, i+1 < L →
    minusX i = minusX (i+1) ∧
    minusZ i = minusZ (i+1) - a i * plusZ i ∧
    plusX (i+1) = plusX i + a i * minusX (i+1) ∧
    plusZ (i+1) = plusZ i
  rightX : minusX (L-1) = -plusZ (L-1)
  rightZ : minusZ (L-1) = plusX (L-1) - a (L-1) * plusZ (L-1)
  atSite : ∀ i : Site 1 L, v i = (plusX (i 0).val, plusZ (i 0).val) ∨
                           v i = (minusX (i 0).val, minusZ (i 0).val)

theorem constant_edges (f : ℕ → ZMod 3) (h : ∀ i, i+1 < L → f (i+1) = f i)
    (j : ℕ) (hj : j < L) : f j = f 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (h j hj).trans (ih (by omega))

theorem full_support {v : Labels L} (C : Cut L v) (hv : v ≠ 0) (s : Site 1 L) : v s ≠ 0 := by
  have hp : 0 < L := Nat.zero_lt_of_lt (s 0).isLt
  have z := constant_edges (L := L) C.plusZ (fun i h => (C.edge i h).2.2.2)
  have x := constant_edges (L := L) C.minusX (fun i h => (C.edge i h).1.symm)
  have hend : L - 1 < L := by omega
  have xz : C.minusX 0 = -C.plusZ 0 := by
    rw [← x (L-1) hend, C.rightX, z (L-1) hend]
  intro hs
  have h0 : C.plusZ 0 = 0 := by
    rcases C.atSite s with a | a
    · rw [a] at hs
      exact (z _ (s 0).isLt).symm.trans (congrArg Prod.snd hs)
    · rw [a] at hs
      have h : C.minusX 0 = 0 := (x _ (s 0).isLt).symm.trans (congrArg Prod.fst hs)
      rwa [xz, neg_eq_zero] at h
  have hx (i) (hi : i < L) : C.minusX i = 0 := by rw [x i hi,xz,h0,neg_zero]
  have hz (i) (hi : i < L) : C.plusZ i = 0 := (z i hi).trans h0
  have he : ∀ i, i+1 < L → C.plusX (i+1) = C.plusX i := by
    intro i h
    rw [(C.edge i h).2.2.1,hx (i+1) h,mul_zero,add_zero]
  have hy (i) (hi : i < L) : C.plusX i = 0 := by
    rw [constant_edges C.plusX he _ hi,C.left,hx 0 hp]
  have hf : ∀ i, i+1 < L → C.minusZ (i+1) = C.minusZ i := by
    intro i h
    rw [(C.edge i h).2.1,hz i (by omega),mul_zero,sub_zero]
  have hw (i) (hi : i < L) : C.minusZ i = 0 := by
    rw [constant_edges C.minusZ hf _ hi, ← constant_edges C.minusZ hf _ hend,
        C.rightZ,hy _ hend,hz _ hend,mul_zero,sub_zero]
  apply hv
  funext i
  rcases C.atSite i with a | a
  · rw [a,hy _ (i 0).isLt,hz _ (i 0).isLt]; rfl
  · rw [a,hx _ (i 0).isLt,hw _ (i 0).isLt]; rfl
end QutritETH
end

/- Spectral.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {U P : Matrix ι ι ℂ}

def SplitPower (U : Matrix ι ι ℂ) (N : ℕ) : Prop :=
  ∃ a b c : ℂ, U^(3*N) = c • (1 : Matrix ι ι ℂ) ∧
    (U^N - a • (1 : Matrix ι ι ℂ)) * (U^N - b • (1 : Matrix ι ι ℂ)) = 0

theorem diag_power (E : OrderedSpectrum U P D) (n : ℕ) :
    U^n * E.basis = E.basis * diagonal (fun i => turn (E.angles i)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, E.eigen_equation,
        Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [turn, pow_succ']

theorem split_gaps (E : OrderedSpectrum U P D) {N : ℕ}
    (hN : 4 ≤ N) (hD : 2*D+2 = 3*N) (h : SplitPower U N) :
    D ≤ 2 * deviatingGaps E.angles (1/4) := by
  obtain ⟨a,b,c,hc,hp⟩ := h
  have fixed (j : Fin D) : turn (E.angles j)^(3*N) = c := by
    have e := congrArg (fun X => E.basisᴴ * X) (diag_power E (3*N))
    rw [hc,Matrix.smul_mul,Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      E.orthonormal,Matrix.one_mul] at e
    have d := congrArg (fun X : Matrix (Fin D) (Fin D) ℂ => X j j) e
    simpa using d.symm
  have sub (x : ℂ) :
      (U^N - x • (1 : Matrix ι ι ℂ)) * E.basis =
      E.basis * diagonal (fun i => turn (E.angles i)^N - x) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,diag_power]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_diagonal]
    ring
  have either (j : Fin D) : turn (E.angles j)^N = a ∨ turn (E.angles j)^N = b := by
    have e := congrArg (fun X : Matrix ι ι ℂ => E.basisᴴ * (X * E.basis)) hp
    rw [Matrix.mul_assoc (U^N - _) (U^N - _) E.basis, sub, ← Matrix.mul_assoc (U^N - _), sub,
        Matrix.mul_assoc E.basis, ← Matrix.mul_assoc, E.orthonormal,
        Matrix.one_mul, diagonal_mul_diagonal,Matrix.zero_mul,Matrix.mul_zero] at e
    have d := congrArg (fun X : Matrix (Fin D) (Fin D) ℂ => X j j) e
    simpa only [diagonal_apply_eq, Matrix.zero_apply, mul_eq_zero, sub_eq_zero] using d
  apply two_power_gaps E.angles hN hD (fun i j => (fixed i).trans (fixed j).symm)
  intro i j k
  rcases either i with h1 | h1 <;> rcases either j with h2 | h2 <;>
    rcases either k with h3 | h3 <;> simp [h1,h2,h3]

end QutritETH
end

/- ShortLine.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pair_polynomial (B C : Matrix ι ι ℂ) (hb : B * B = C) (hc : C * C = B)
    (hu : B * C = 1) :
    (B+C) * (B+C) = (B+C) + (2:ℂ) • (1 : Matrix ι ι ℂ) := by
  have h := mul_eq_one_comm.mp hu
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hb,hc,hu,h]
  module

theorem two_roots (T X : Matrix ι ι ℂ) (a b : ℂ)
    (he : X = a • (1 : Matrix ι ι ℂ) + b • T)
    (ht : T*T = T + (2:ℂ) • (1 : Matrix ι ι ℂ)) :
    ∃ u v : ℂ, (X-u • (1 : Matrix ι ι ℂ)) * (X-v • (1 : Matrix ι ι ℂ)) = 0 := by
  refine ⟨a+2*b,a-b,?_⟩
  have e : X-(a+2*b) • (1 : Matrix ι ι ℂ) = b • (T-(2:ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [he]; module
  have f : X-(a-b) • (1 : Matrix ι ι ℂ) = b • (T+1) := by rw [he]; module
  rw [e,f,Matrix.smul_mul,Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, ht]
  module

variable {L : ℕ} (S : WeylSystem (Labels L) (Chain L))

def Separates (X : Op L) (F : Finset (Labels L)) : Prop :=
  ∀ v, v ∉ F → ∃ (A : Op L) (c : ℂ),
    Aᴴ * A = 1 ∧ A * X = X * A ∧ c ≠ 1 ∧ Aᴴ * (S.W v)ᴴ * A = c • (S.W v)ᴴ

theorem line_pair (hu : ∀ v, (S.W v)ᴴ * S.W v = 1)
    (X R : Op L) (hR : Rᴴ * R = 1) (hRX : R * X = X * R)
    (hr : ∀ v, Rᴴ * S.W v * R = S.W (-v))
    (e : Labels L) (he : e ≠ 0) (he' : e ≠ -e)
    (hs : Separates S X {0,e,-e}) :
    ∃ a b : ℂ, X = a • (1 : Op L) + b • (S.W e + S.W (-e)) := by
  obtain ⟨a,ha⟩ := drop_labels S hu X _ hs
  have hn : (0 : Labels L) ∉ ({e,-e} : Finset (Labels L)) := by
    simp [Ne.symm he, eq_comm (a := (0 : Labels L)),he]
  rw [Finset.sum_insert hn,Finset.sum_insert (by simpa using he'),
      Finset.sum_singleton, S.ident] at ha
  have eq : Rᴴ * X * R = X := by rw [Matrix.mul_assoc, ← hRX, ← Matrix.mul_assoc,hR,Matrix.one_mul]
  have ha' := congrArg (fun Y => Rᴴ * Y * R) ha
  change Rᴴ * X * R = _ at ha'
  rw [eq] at ha'
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    hr,hR,neg_neg] at ha'
  refine ⟨a 0,(a e+a (-e))/2,?_⟩
  calc
    X = (1/2:ℂ) • X + (1/2:ℂ) • X := by module
    _ = _ := by
      conv => lhs; lhs; rw [ha]
      conv => lhs; rhs; rw [ha']
      module

theorem split_of_line (hu : ∀ v, (S.W v)ᴴ * S.W v = 1)
    (U R : Op L) (N : ℕ) (hR : Rᴴ * R = 1) (hRU : Commute R U)
    (hr : ∀ v, Rᴴ * S.W v * R = S.W (-v))
    (e : Labels L) (he : e ≠ 0) (he' : e ≠ -e)
    (he2 : S.W e * S.W e = S.W (-e))
    (hsep : Separates S (U^N) {0,e,-e})
    (hsep' : Separates S (U^(3*N)) {0}) : SplitPower U N := by
  obtain ⟨a,b,hab⟩ := line_pair S hu (U^N) R hR (hRU.pow_right N).eq hr e he he' hsep
  have inv := hu e
  rw [S.adj] at inv
  have en := congrArg Matrix.conjTranspose he2
  rw [conjTranspose_mul,S.adj,S.adj,neg_neg] at en
  have et := pair_polynomial (S.W e) (S.W (-e)) he2 en (mul_eq_one_comm.mp inv)
  obtain ⟨u,v,h⟩ := two_roots _ _ _ _ hab et
  obtain ⟨c,hc⟩ := drop_labels S hu _ _ hsep'
  rw [Finset.sum_singleton, S.ident] at hc
  exact ⟨u,v,c 0,hc,h⟩
end QutritETH
end

/- Detector.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix

namespace QutritETH
variable {L : ℕ} (S : WeylSystem (Labels L) (Chain L))

theorem cov_power (M : Labels L → Labels L) (U : Op L) (hu : Uᴴ * U = 1)
    (hm : ∀ v, Uᴴ * S.W (M v) * U = S.W v)
    (w : Labels L) (n : ℕ) :
    S.W (M^[n] w) * U^n = U^n * S.W w := by
  have step (v) : S.W (M v) * U = U * S.W v := by
    have h := congrArg (fun X => U * X) (hm v)
    simp only [← Matrix.mul_assoc, mul_eq_one_comm.mp hu, Matrix.one_mul] at h
    exact h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ', ← Matrix.mul_assoc,step,Matrix.mul_assoc,ih,
        Matrix.mul_assoc]

theorem conj_character (v w : Labels L) (h : ¬ Commute (S.W (-v)) (S.W w))
    (hw : (S.W w)ᴴ * S.W w = 1) :
    ∃ c : ℂ, c ≠ 1 ∧ (S.W w)ᴴ * (S.W v)ᴴ * S.W w = c • (S.W v)ᴴ := by
  obtain ⟨a,_,ha⟩ := S.prod (-v) w
  obtain ⟨b,hb,hb'⟩ := S.prod w (-v)
  rw [add_comm w (-v)] at hb'
  have nz : b ≠ 0 := by intro h0; simp [h0] at hb
  refine ⟨a/b,?_,?_⟩
  · intro h1
    have h2 := (div_eq_one_iff_eq nz).mp h1
    exact h (ha.trans (by rw [h2,hb']))
  · have e : S.W (-v) * S.W w = (a/b) • (S.W w * S.W (-v)) := by
      rw [ha,hb',smul_smul, div_mul_cancel₀ _ nz]
    rw [S.adj v,Matrix.mul_assoc,e,Matrix.mul_smul, ← Matrix.mul_assoc,hw, Matrix.one_mul]

def Detected (M : Labels L → Labels L) (n : ℕ) (F : Finset (Labels L)) : Prop :=
  ∀ v, v ∉ F → ∃ w, M^[n] w = w ∧ ¬ Commute (S.W (-v)) (S.W w)

theorem separation_from_action (M : Labels L → Labels L) (U : Op L) (hu : Uᴴ * U = 1)
    (hm : ∀ v, Uᴴ * S.W (M v) * U = S.W v)
    (hw : ∀ w, (S.W w)ᴴ * S.W w = 1)
    (n : ℕ) (F : Finset (Labels L)) (hd : Detected S M n F) :
    Separates S (U^n) F := by
  intro v hv
  obtain ⟨w,hfix,hc⟩ := hd v hv
  have e := cov_power S M U hu hm w n
  rw [hfix] at e
  obtain ⟨c,hn,hch⟩ := conj_character S v w hc (hw w)
  exact ⟨_,c,hw w,e,hn,hch⟩
end QutritETH
end

/- Singer.lean -/
section
namespace QutritETH

theorem field_generator (n : ℕ) (hn : 0 < n) :
    ∃ ζ : GaloisField 3 (2*n), orderOf ζ = 3^n+1 ∧ ζ ≠ 0 ∧
      ζ * iterateFrobenius (GaloisField 3 (2*n)) 3 n ζ = 1 := by
  let K := GaloisField 3 (2*n)
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have eq : orderOf g = (3^n+1) * (3^n-1) := by
    rw [hg, Nat.card_units, GaloisField.card 3 (2*n) (by omega), Nat.mul_comm 2 n, pow_mul]
    have pos : 1 ≤ (3:ℕ)^n := Nat.one_le_pow n 3 (by decide)
    rw [Nat.mul_sub, mul_one,add_mul,one_mul,pow_two]
    omega
  have large : 3 ≤ (3:ℕ)^n := Nat.pow_one 3 ▸ Nat.pow_le_pow_right (by decide : 0 < 3) hn
  have nz : orderOf g ≠ 0 := by rw [eq]; exact Nat.mul_ne_zero (by omega) (by omega)
  have hd : (3^n+1) ∣ orderOf g := by rw [eq]; exact dvd_mul_right _ _
  let u := g^(orderOf g / (3^n+1))
  have e : orderOf (u : K) = 3^n+1 :=
    orderOf_units.trans (orderOf_pow_orderOf_div nz hd)
  refine ⟨(u : K),e,u.ne_zero,?_⟩
  rw [iterateFrobenius_def, ← pow_succ', ← e, pow_orderOf_eq_one]

end QutritETH
end

/- Degree.lean -/
section
open IntermediateField
namespace QutritETH

theorem full_degree {n : ℕ} (hn : 0 < n) (ζ : GaloisField 3 (2*n))
    (hζ : orderOf ζ = 3^n+1) :
    (minpoly (ZMod 3) ζ).natDegree = 2*n := by
  let E := IntermediateField.adjoin (ZMod 3) ({ζ} : Set (GaloisField 3 (2*n)))
  let x : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self _ ζ⟩
  let d := Module.finrank (ZMod 3) E
  have eq : d = (minpoly (ZMod 3) ζ).natDegree :=
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ)
  have tower : d * Module.finrank E (GaloisField 3 (2*n)) = 2*n := by
    unfold d
    rw [Module.finrank_mul_finrank, GaloisField.finrank 3 (by omega)]
  have card : Nat.card E = 3^d := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card]
  have hx : orderOf x = orderOf ζ := orderOf_injective E.val.toMonoidHom E.val.injective x
    |>.symm
  have low : n < d := by
    have b := orderOf_le_card (x := x)
    rw [hx,hζ,card] at b
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  rw [← eq]
  let t := Module.finrank E (GaloisField 3 (2*n))
  change d * t = 2*n at tower
  have e : t = 1 := by
    by_cases h : t = 0
    · rw [h,mul_zero] at tower; omega
    by_contra h'
    have := Nat.mul_le_mul_left d (show 2 ≤ t by omega)
    omega
  rwa [e,mul_one] at tower

end QutritETH
end

/- Reciprocal.lean -/
section
open Polynomial
namespace QutritETH

theorem reciprocal_generator {n : ℕ} (hn : 0 < n) (ζ : GaloisField 3 (2*n))
    (hζ : orderOf ζ = 3^n+1) (hz : ζ ≠ 0)
    (hi : ζ * iterateFrobenius (GaloisField 3 (2*n)) 3 n ζ = 1) :
    let h := minpoly (ZMod 3) ζ
    h.reverse = h ∧ h.coeff 0 = 1 ∧ h.eval 1 ≠ 0 := by
  let K := GaloisField 3 (2*n)
  let f : K →ₐ[ZMod 3] K :=
    { iterateFrobenius K 3 n with
      commutes' := by
        intro a
        rw [← ZMod.natCast_zmod_val a, map_natCast]
        exact map_natCast (iterateFrobenius K 3 n) _ }
  let h := minpoly (ZMod 3) ζ
  have hint : IsIntegral (ZMod 3) ζ := Algebra.IsIntegral.isIntegral _
  have hm : h.Monic := minpoly.monic hint
  have he : h.eval 1 ≠ 0 := by
    intro ha
    have hb : aeval (1 : ZMod 3) h = 0 := by
      rw [aeval_def]
      exact ha
    have hc : h = minpoly (ZMod 3) (1:ZMod 3) :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hb hm
    have hd : h.natDegree = 2*n := full_degree hn ζ hζ
    rw [hc, minpoly.eq_X_sub_C', natDegree_X_sub_C] at hd
    omega
  have hf : f ζ = ζ⁻¹ := by
    apply mul_left_cancel₀ hz
    rw [mul_inv_cancel₀ hz]
    exact hi
  have hdvd : h ∣ h.reverse := by
    have hzero : aeval (ζ⁻¹) h = 0 := hf ▸ minpoly.aeval_algHom (ZMod 3) f ζ
    let _ : Invertible (ζ⁻¹) := invertibleOfNonzero (inv_ne_zero hz)
    apply minpoly.dvd
    rw [aeval_def]
    rw [aeval_def] at hzero
    have e := (eval₂_reverse_eq_zero_iff (algebraMap (ZMod 3) K) (ζ⁻¹) h).mpr hzero
    rwa [invOf_eq_inv, inv_inv] at e
  have factor := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hm hdvd
    (reverse_natDegree_le h)
  have hone : h.reverse.eval 1 = h.eval 1 := by
    let _ : Invertible (1 : ZMod 3) := invertibleOfNonzero one_ne_zero
    have e := eval₂_reverse_mul_pow (RingHom.id (ZMod 3)) 1 h
    simpa only [invOf_eq_inv, inv_one, one_pow, mul_one, eval₂_id] using e
  have lead : h.reverse.leadingCoeff = 1 := by
    apply mul_left_cancel₀ he
    calc
      _ = eval 1 (h * C h.reverse.leadingCoeff) := by rw [eval_mul,eval_C]
      _ = h.eval 1 * 1 := by rw [← factor,hone,mul_one]
  have rev : h.reverse = h := by rw [factor,lead,map_one,mul_one]
  have h0 : h.coeff 0 = 1 := by rw [← rev,coeff_zero_reverse,hm.leadingCoeff]
  exact ⟨rev,h0,he⟩

theorem exists_reciprocal (n : ℕ) (hn : 0 < n) :
    ∃ (h : Polynomial (ZMod 3)) (ζ : GaloisField 3 (2*n)),
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2*n ∧
      h.reverse = h ∧ h.coeff 0 = 1 ∧ h.eval 1 ≠ 0 ∧
      aeval ζ h = 0 ∧ orderOf ζ = 3^n+1 := by
  obtain ⟨ζ,hζ,hz,hi⟩ := field_generator n hn
  obtain ⟨hr,hc,he⟩ := reciprocal_generator hn ζ hζ hz hi
  have hint : IsIntegral (ZMod 3) ζ := Algebra.IsIntegral.isIntegral _
  exact ⟨_,ζ,minpoly.monic hint,minpoly.irreducible hint,full_degree hn ζ hζ,
    hr,hc,he,minpoly.aeval _ _,hζ⟩

end QutritETH
end

/- Criteria.lean -/
section
open PhysicsCommons.FloquetETH
namespace QutritETH

/-- Sufficient conditions with no assumed gap counts or ETH estimates. -/
theorem criterion (F : LocalCircuitFamily 1 3)
    (hg : ∀ g, Preserves (F.gates g))
    (hd : ∀ L, 2 ≤ L → LabelDynamics (period F L))
    (hp : ∀ L, 2 ≤ L → SplitPower (period F L) (3^(L-1)+1))
    (hs : ∀ L, 2 ≤ L → Nonempty (OrderedSpectrum (period F L) (proj L 0) (dim L))) :
    HasNonclockStrongETH F parity 0 := by
  let E := fun L h => Classical.choice (hs L h)
  refine ⟨gate_charge F hg, 2, 2, 1/4, 1/2, by norm_num, by norm_num, by norm_num,
    by norm_num, E, ?_, ?_⟩
  · intro L hL
    have hd' : 2 * dim L = 3^L + 1 := even_card L
    constructor
    · rw [chain_card]
      exact_mod_cast sector_growth L (dim L) hL hd'
    · have hpow : 3^L = 3 * (3:ℕ)^(L-1) := by
        conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
      have hN : 4 ≤ 3^(L-1)+1 := by
        have : (3:ℕ)^1 ≤ 3^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have d := split_gaps (E L hL) hN (by omega) (hp L hL)
      have er : (dim L:ℝ) ≤ 2 * (deviatingGaps (E L hL).angles (1/4):ℝ) := by exact_mod_cast d
      change (1:ℝ)/2 * (dim L:ℝ) ≤ (deviatingGaps (E L hL).angles (1/4):ℝ)
      linarith
  · intro k
    refine ⟨fun L => 2 * envelope k L, ?_, ?_⟩
    · simpa only [mul_zero] using (envelope_tendsto k).const_mul (2:ℝ)
    · intro L hL
      exact ⟨by unfold envelope; positivity, uniform_from_tracks (E L hL) hL
        (tracks_of_dynamics (hd L hL)) k⟩
end QutritETH
end

/- CircuitCriterion.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

variable {L : ℕ}

/-- This is the remaining orbit certificate, independent of the ordered
    sector spectrum. Its hypotheses do not involve level gaps or estimates. -/
def ActionData (U : Op L) : Prop :=
  let N := 3^(L-1)+1
  ∃ (K : Type) (_ : Field K) (_ : Fintype K)
    (S : WeylSystem (Labels L) (Chain L)) (A B : Labels L → Labels L)
    (p : Labels L →+ K) (σ : K →+* K) (ζ : K)
    (R : Op L) (e : Labels L),
    (∀ v, (S.W v)ᴴ * S.W v = 1) ∧
    (∀ (s : Finset (Site 1 L)) (v : Labels L), supp v ⊆ s →
      ∃ X : Operator 3 s, embedOperator (Function.Embedding.subtype (· ∈ s)) X = S.W v) ∧
    (∀ v, Uᴴ * S.W (B (A v)) * U = S.W v) ∧
    Doubles A ∧ Doubles B ∧
    (∀ v, B (A v) = v → Nonempty (Cut L v)) ∧
    (∀ v, p v = 0 → B (A (B (A v) - v)) = B (A v) - v) ∧
    orderOf ζ = N ∧ ζ * σ ζ = 1 ∧ (∀ v, p (B (A v)) = ζ * p v) ∧
    Uᴴ * U = 1 ∧ Rᴴ * R = 1 ∧ Commute R U ∧ (∀ v, Rᴴ * S.W v * R = S.W (-v)) ∧
    e ≠ 0 ∧ e ≠ -e ∧ S.W e * S.W e = S.W (-e) ∧
    Detected S (B ∘ A) N {0,e,-e} ∧ Detected S (B ∘ A) (3*N) {0}

theorem action_implications (U : Op L) (h : ActionData U) :
    LabelDynamics U ∧ SplitPower U (3^(L-1)+1) := by
  obtain ⟨K,fk,tk,S,A,B,p,σ,ζ,R,e,hu,hl,hm,ha,hb,cut,hk,hn,hζ,hp,
    hU,hR,hRU,hr,he,he',he2,d,d'⟩ := h
  constructor
  · refine ⟨K,fk,tk,S,A,B,p,σ,ζ,hu,hl,hm,ha,hb,?_,hk,hn,hζ,hp⟩
    intro v hv hne
    obtain ⟨C⟩ := cut v hv
    exact full_support C hne
  · exact split_of_line S hu U R _ hR hRU hr e he he' he2
      (separation_from_action S (B ∘ A) U hU hm hu _ _ d)
      (separation_from_action S (B ∘ A) U hU hm hu _ _ d')

/-- Conditional theorem only. The data and the simple spectrum must be built. -/
theorem circuit_criterion (F : LocalCircuitFamily 1 3)
    (hg : ∀ g, Preserves (F.gates g))
    (ha : ∀ L, 2 ≤ L → ActionData (period F L))
    (hs : ∀ L, 2 ≤ L → Nonempty (OrderedSpectrum (period F L) (proj L 0) (dim L))) :
    HasNonclockStrongETH F parity 0 :=
  criterion F hg (fun L h => (action_implications _ (ha L h)).1)
    (fun L h => (action_implications _ (ha L h)).2) hs

end QutritETH
end

/- Samples.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

def Samples {ι : Type} [Fintype ι] (U R : Matrix ι ι ℂ) : Prop :=
  ∃ Z : Matrix ι ι ℂ →ₗ[ℂ] (ι → ℂ),
    ∀ X Y : Matrix ι ι ℂ, Commute U X → Commute R X → Commute U Y → Commute R Y →
      Z X = Z Y → X = Y

variable {L : ℕ}
variable (S : WeylSystem (Labels L) (Chain L))

noncomputable def readout (r : Chain L → Labels L) : Op L →ₗ[ℂ] (Chain L → ℂ) where
  toFun X i := ((S.W (r i))ᴴ * X).trace
  map_add' X Y := by ext i; simp only [Matrix.mul_add,trace_add, Pi.add_apply]
  map_smul' c X := by ext i; simp only [Matrix.mul_smul,trace_smul,Pi.smul_apply,RingHom.id_apply]

theorem readout_ext (hu : ∀ v, (S.W v)ᴴ * S.W v = 1) (X Y : Op L)
    (he : ∀ v, ((S.W v)ᴴ * X).trace = ((S.W v)ᴴ * Y).trace) : X = Y := by
  obtain ⟨a,ha⟩ := global_span S hu X
  obtain ⟨b,hb⟩ := global_span S hu Y
  have eq : a = b := by
    funext v
    have e := he v
    rw [ha,hb,extract S hu _ _ _ (Finset.mem_univ v),extract S hu _ _ _ (Finset.mem_univ v)] at e
    exact mul_right_cancel₀ (show (Fintype.card (Chain L):ℂ) ≠ 0 by
      exact_mod_cast (Fintype.card_pos (α := Chain L)).ne') e
  rw [ha,hb,eq]

theorem readout_fixed (A X : Op L) (hA : Aᴴ * A = 1) (hX : Commute A X)
    (v w : Labels L) (he : Aᴴ * S.W w * A = S.W v) :
    ((S.W v)ᴴ * X).trace = ((S.W w)ᴴ * X).trace := by
  have h := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc] at h
  rw [←h,trace_transport _ _ _ hA hX.eq]

def Covers (M : Labels L → Labels L) (r : Chain L → Labels L) : Prop :=
  ∀ v, ∃ (i : Chain L) (n : ℕ), M^[n] v = r i ∨ M^[n] v = -r i

theorem samples_of_cover (M : Labels L → Labels L) (U R : Op L)
    (hu : ∀ v, (S.W v)ᴴ * S.W v = 1)
    (hU : Uᴴ * U = 1) (hR : Rᴴ * R = 1)
    (hm : ∀ v, Uᴴ * S.W (M v) * U = S.W v)
    (hr : ∀ v, Rᴴ * S.W v * R = S.W (-v))
    (r : Chain L → Labels L) (hc : Covers M r) : Samples U R := by
  refine ⟨readout S r,?_⟩
  intro X Y hX gX hY gY hz
  apply readout_ext S hu
  intro v
  obtain ⟨i,n,hn⟩ := hc v
  have e (Z : Op L) (hZ : Commute U Z) (gZ : Commute R Z) :
      ((S.W v)ᴴ * Z).trace = readout S r Z i := by
    have step (m : ℕ) : ((S.W v)ᴴ * Z).trace = ((S.W (M^[m] v))ᴴ * Z).trace := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (readout_fixed S U Z hU hZ _ _ (hm _))
    rw [step n]
    rcases hn with h | h
    · rw [h]; rfl
    · rw [h]
      exact readout_fixed S R Z hR gZ _ _ (hr _)
  exact (e X hX gX).trans ((congrFun hz i).trans (e Y hY gY).symm)
end QutritETH
end

/- Simplicity.lean -/
section
open Matrix
open scoped Matrix
namespace QutritETH

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Full (ι : Type) := Matrix ι ι ℂ

noncomputable def rotate (B : Full ι) : Full ι →ₗ[ℂ] Full ι where
  toFun X := B * X * Bᴴ
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem rotate_inj (B : Full ι) (hb : Bᴴ * B = 1) : Function.Injective (rotate B) := by
  intro X Y h
  have e (Z : Full ι) : Bᴴ * rotate B Z * B = Z := by
    change Bᴴ * (B * Z * Bᴴ) * B = Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hb,Matrix.one_mul,Matrix.mul_assoc,hb,
      Matrix.mul_one]
  exact (e X).symm.trans ((congrArg (fun M => Bᴴ * M * B) h).trans (e Y))

theorem rotate_commutes (B U : Full ι) (hb : Bᴴ * B = 1) (d : ι → ℂ)
    (he : U * B = B * diagonal d) (X : Full ι) (hc : Commute (diagonal d) X) :
    Commute U (rotate B X) := by
  have right := mul_eq_one_comm.mp hb
  have eq : Bᴴ * U = diagonal d * Bᴴ := by
    calc
      _ = Bᴴ * (U * B) * Bᴴ := by simp only [Matrix.mul_assoc, right, Matrix.mul_one]
      _ = _ := by rw [he,← Matrix.mul_assoc, hb, Matrix.one_mul]
  change U * (B * X * Bᴴ) = B * X * Bᴴ * U
  rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U,he, Matrix.mul_assoc (B * X),eq,
      Matrix.mul_assoc B (diagonal d) X,hc.eq,← Matrix.mul_assoc B X,Matrix.mul_assoc (B * X)]

theorem simple_from_samples (U R B : Full ι) (u r : ι → ℂ)
    (hb : Bᴴ * B = 1) (hu : U * B = B * diagonal u) (hr : R * B = B * diagonal r)
    (hs : Samples U R) (i j : ι) (h1 : u i = u j) (h2 : r i = r j) : i = j := by
  obtain ⟨Z,hZ⟩ := hs
  let D : (ι → ℂ) →ₗ[ℂ] Full ι :=
    { toFun := diagonal
      map_add' := fun x y => (diagonal_add x y).symm
      map_smul' := fun c x => diagonal_smul c x }
  let T := Z.comp ((rotate B).comp D)
  have dc (d x : ι → ℂ) : Commute (diagonal d) (D x) := by
    change diagonal d * diagonal x = diagonal x * diagonal d
    simp only [diagonal_mul_diagonal,mul_comm]
  have cx (x) := rotate_commutes B U hb u hu (D x) (dc u x)
  have cy (x) := rotate_commutes B R hb r hr (D x) (dc r x)
  have inj : Function.Injective T := by
    intro x y e
    have hy := rotate_inj B hb (hZ _ _ (cx x) (cy x) (cx y) (cy y) e)
    change diagonal x = diagonal y at hy
    exact diagonal_injective hy
  let X : Full ι := Matrix.single i j 1
  have hx (d : ι → ℂ) (h : d i = d j) : Commute (diagonal d) X := by
    change diagonal d * X = X * diagonal d
    ext a b
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    unfold X
    rw [Matrix.single_apply]
    split
    next hh =>
      obtain ⟨rfl,rfl⟩ := hh
      simpa using h
    next => simp
  obtain ⟨x,hx'⟩ := LinearMap.surjective_of_injective inj (Z (rotate B X))
  have he := rotate_inj B hb (hZ _ _ (cx x) (cy x)
    (rotate_commutes B U hb u hu X (hx u h1))
    (rotate_commutes B R hb r hr X (hx r h2)) hx')
  change diagonal x = Matrix.single i j (1:ℂ) at he
  by_contra hij
  have e := congrArg (fun A : Full ι => A i j) he
  simp [hij] at e
end QutritETH
end

/- Joint.lean -/
section
open Matrix Module
open scoped Matrix Function
namespace QutritETH

theorem joint_basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n)
    (T : Fin 3 → Module.End ℂ E) (hT : ∀ i, (T i).IsSymmetric)
    (hC : Pairwise (Commute on T)) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (d : Fin 3 → Fin n → ℂ),
      ∀ i j, T i (b j) = d i j • b j := by
  classical
  let I := (i : Fin 3) → (T i).Eigenvalues
  let _ : Fintype I := Fintype.ofFinite I
  let f : I → Fin 3 → ℂ := fun x i => (x i).val
  have hf : Function.Injective f := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun h i)
  let V : I → Submodule ℂ E := fun x => ⨅ i, (T i).eigenspace (f x i)
  have ho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT).comp hf
  have htop : iSup V = ⊤ := by
    apply top_unique
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hC]
    apply iSup_le
    intro x
    by_cases h : ∀ i, (T i).HasEigenvalue (x i)
    · exact le_iSup V (fun i => ⟨x i,h i⟩)
    · push Not at h
      obtain ⟨i,hi⟩ := h
      rw [Module.End.hasEigenvalue_iff, not_not] at hi
      exact le_trans (iInf_le _ i) (hi ▸ bot_le)
  have hi : DirectSum.IsInternal V := by
    apply (OrthogonalFamily.isInternal_iff ho).mpr
    rw [htop,Submodule.top_orthogonal_eq_bot]
  refine ⟨hi.subordinateOrthonormalBasis hn ho,
    fun i j => f (hi.subordinateOrthonormalBasisIndex hn j ho) i,?_⟩
  intro i j
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp
    (hi.subordinateOrthonormalBasis_subordinate hn j ho) i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem joint_matrix (H : Fin 3 → Full ι) (hH : ∀ i, (H i).IsHermitian)
    (hC : Pairwise (Commute on H)) :
    ∃ (B : Full ι) (d : Fin 3 → ι → ℂ), Bᴴ * B = 1 ∧
      ∀ i, H i * B = B * diagonal (d i) := by
  let T : Fin 3 → Module.End ℂ (EuclideanSpace ℂ ι) := fun i => (H i).toEuclideanLin
  have hs (i) : (T i).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH i)
  have he : Pairwise (Commute on T) := by
    intro i j h
    have e := congrArg (toLpLin 2 2) (hC h).eq
    rw [Matrix.toLpLin_mul 2 2 2,Matrix.toLpLin_mul 2 2 2] at e
    exact e
  obtain ⟨b,d,hb⟩ := joint_basis finrank_euclideanSpace T hs he
  let f := Fintype.equivFin ι
  let B : Full ι := fun i j => b (f j) i
  refine ⟨B,fun k i => d k (f i),?_,?_⟩
  · ext i j
    have e := b.inner_eq_ite (f i) (f j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at e
    simp only [f.injective.eq_iff] at e
    rw [Matrix.one_apply]
    exact e
  · intro k
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrArg (fun v : EuclideanSpace ℂ ι => v i) (hb k (f j))
end QutritETH
end

/- Ordering.lean -/
section
open PhysicsCommons.FloquetETH Finset Matrix
open scoped Matrix
namespace QutritETH

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

omit [Fintype ι] in
theorem order_phases (s : Finset ι) (a : ι → ℝ)
    (hin : Set.InjOn a s) (hc : s.card = D) :
    ∃ f : Fin D → ι, Function.Injective f ∧ univ.image f = s ∧ StrictMono (a ∘ f) := by
  let t := s.image a
  have eq : t.card = D := (card_image_of_injOn hin).trans hc
  let e := t.orderEmbOfFin eq
  have h (i : Fin D) : ∃ j ∈ s, a j = e i := mem_image.mp (t.orderEmbOfFin_mem eq i)
  choose f hf he using h
  have ha : a ∘ f = e := funext he
  have hi : Function.Injective f := by
    intro i j h
    apply e.injective
    rw [←he,←he,h]
  refine ⟨f,hi,?_,ha.symm ▸ e.strictMono⟩
  apply eq_of_subset_of_card_le
  · intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact hf j
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,hc]

theorem project_columns (B : Full ι) (s : Finset ι) (f : Fin D → ι)
    (h : Function.Injective f) (hf : univ.image f = s) :
    B.submatrix id f * (B.submatrix id f)ᴴ = B * sectorProjector s * Bᴴ := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  unfold sectorProjector
  simp only [Matrix.mul_diagonal,conjTranspose_apply,submatrix_apply,id_eq,ite_mul,mul_ite,
    mul_zero,zero_mul,mul_one]
  have es : (univ.filter (fun i => i ∈ s)) = s := by ext; simp
  rw [← Finset.sum_filter,es,←hf, Finset.sum_image h.injOn]

theorem order_joint (U R P B : Full ι) (r : ι → ℂ) (a : ι → ℝ)
    (hb : Bᴴ * B = 1) (hu : U * B = B * diagonal (turn ∘ a))
    (hr : R * B = B * diagonal r) (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    (s : Finset ι) (hc : s.card = D) (hp : B * sectorProjector s * Bᴴ = P)
    (hs : ∀ i ∈ s, r i = 1) (hz : Samples U R) :
    Nonempty (OrderedSpectrum U P D) := by
  have hin : Set.InjOn a s := by
    intro i hi j hj e
    exact simple_from_samples U R B _ _ hb hu hr hz i j (congrArg turn e)
      ((hs _ hi).trans (hs _ hj).symm)
  obtain ⟨f,hf,hi,ho⟩ := order_phases s a hin hc
  refine ⟨⟨a ∘ f,fun i => ha _,ho,B.submatrix id f,?_,
    (project_columns B s f hf hi).trans hp,?_⟩⟩
  · rw [Matrix.conjTranspose_submatrix,
        ← Matrix.submatrix_mul Bᴴ B f id f Function.bijective_id, hb, Matrix.submatrix_one f hf]
  · ext i j
    rw [Matrix.mul_diagonal]
    have e := congrArg (fun X : Full ι => X i (f j)) hu
    rw [Matrix.mul_diagonal] at e
    exact e
end QutritETH
end

/- UnitaryPhase.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

theorem unit_turn (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ x : ℝ, (0 ≤ x ∧ x < 1) ∧ turn x = z := by
  obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff z).mp hz
  let u := t / (2 * Real.pi)
  refine ⟨Int.fract u,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  rw [←ht]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-⌊u⌋,?_⟩
  have e : 2 * (Real.pi : ℂ) * (u:ℂ) = (t:ℂ) := by
    have ex : 2 * Real.pi * u = t := mul_div_cancel₀ _ (by positivity)
    exact_mod_cast ex
  rw [Int.fract]
  push_cast
  linear_combination Complex.I * e

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem phase_of_diag (U B : Full ι) (hU : Uᴴ * U = 1) (hb : Bᴴ * B = 1)
    (d : ι → ℂ) (h : U * B = B * diagonal d) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i ∧ a i < 1) ∧ U * B = B * diagonal (turn ∘ a) := by
  have he : (U * B)ᴴ * (U * B) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,Matrix.one_mul,hb]
  rw [h,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,hb,Matrix.one_mul,
      diagonal_conjTranspose,diagonal_mul_diagonal] at he
  have hz (i : ι) : ‖d i‖ = 1 := by
    have e := congrArg (fun X : Full ι => X i i) he
    rw [diagonal_apply_eq,Matrix.one_apply_eq, Pi.star_apply] at e
    have en := congrArg norm e
    rw [norm_mul,norm_star,norm_one] at en
    nlinarith [norm_nonneg (d i)]
  choose a ha hφ using fun i => unit_turn (d i) (hz i)
  have e : turn ∘ a = d := funext hφ
  exact ⟨a,ha,by rw [e,h]⟩

end QutritETH
end

/- JointUnitary.lean -/
section
open Matrix PhysicsCommons.FloquetETH
open scoped Matrix Function
namespace QutritETH

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem joint_unitary (U P : Full ι)
    (hu : Uᴴ * U = 1) (hp : Pᴴ = P) (hc : Commute U P) :
    ∃ (B : Full ι) (d r : ι → ℂ), Bᴴ * B = 1 ∧
      U * B = B * diagonal d ∧ P * B = B * diagonal r := by
  let X := U + Uᴴ
  let Y := Complex.I • (U - Uᴴ)
  let H : Fin 3 → Full ι := ![X,Y,P]
  have hX : Xᴴ = X := by simp [X,add_comm]
  have hY : Yᴴ = Y := by
    simp only [Y,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I]
    module
  have hH : ∀ i, (H i).IsHermitian := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
    · exact hp
  have xu : Commute U Uᴴ := (mul_eq_one_comm.mp hu).trans hu.symm
  have cpu : Commute P Uᴴ := by
    have h := congrArg Matrix.conjTranspose hc.eq
    rw [conjTranspose_mul,conjTranspose_mul,hp] at h
    exact h
  have xy : Commute X Y := by
    change X * Y = Y * X
    have e : Commute X (U - Uᴴ) :=
      ((Commute.refl U).add_left xu.symm).sub_right (xu.add_left (Commute.refl Uᴴ))
    unfold Y
    rw [Matrix.mul_smul,Matrix.smul_mul,e.eq]
  have xp : Commute X P := hc.add_left cpu.symm
  have yp : Commute Y P := by
    change Y * P = P * Y
    unfold Y
    rw [Matrix.smul_mul,Matrix.mul_smul,(hc.sub_left cpu.symm).eq]
  have hC : Pairwise (Commute on H) := by
    intro i j _
    fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | exact xy | exact xy.symm | exact xp |
        exact xp.symm | exact yp | exact yp.symm
  obtain ⟨B,d,hb,he⟩ := joint_matrix H hH hC
  let r := fun i => (d 0 i - Complex.I * d 1 i)/2
  refine ⟨B,r,d 2,hb,?_,he 2⟩
  have ex : X * B = B * diagonal (d 0) := he 0
  have ey : Y * B = B * diagonal (d 1) := he 1
  have e : U = (1/2:ℂ) • (X - Complex.I • Y) := by
    unfold X Y
    rw [smul_smul,Complex.I_mul_I]
    module
  rw [e,Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,ex,ey]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.mul_diagonal,r]
  ring

theorem sector_trace (s : Finset ι) : (sectorProjector s).trace = (s.card:ℂ) := by
  unfold sectorProjector
  rw [trace_diagonal,Finset.sum_boole]
  have h : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [h]

theorem ordered_from_samples (U : Full ι) (s : Finset ι)
    (hu : Uᴴ * U = 1) (hc : Commute U (sectorProjector s))
    (hz : Samples U (sectorProjector s)) :
    Nonempty (OrderedSpectrum U (sectorProjector s) s.card) := by
  let P := sectorProjector s
  have hp : Pᴴ = P := by
    unfold P sectorProjector
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hi : P * P = P := by
    unfold P sectorProjector
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    split <;> simp
  obtain ⟨B,d,r,hb,hd,hr⟩ := joint_unitary U P hu hp hc
  obtain ⟨a,ha,he⟩ := phase_of_diag U B hu hb d hd
  let t := Finset.univ.filter (fun i => r i = 1)
  have hi' : diagonal r * diagonal r = diagonal r := by
    have e := congrArg (fun X => Bᴴ * (X * B)) hi
    rw [Matrix.mul_assoc P P,hr,← Matrix.mul_assoc P,hr,Matrix.mul_assoc B,
        ← Matrix.mul_assoc Bᴴ,← Matrix.mul_assoc Bᴴ,hb,Matrix.one_mul,Matrix.one_mul] at e
    exact e
  have e : sectorProjector t = diagonal r := by
    rw [diagonal_mul_diagonal] at hi'
    unfold sectorProjector
    congr 1
    funext i
    have h := congrArg (fun X : Full ι => X i i) hi'
    rw [diagonal_apply_eq,diagonal_apply_eq] at h
    have h' : r i * (r i - 1) = 0 := by rw [mul_sub,mul_one,h,sub_self]
    rcases mul_eq_zero.mp h' with e | e
    · simp [t,e]
    · simp [t,sub_eq_zero.mp e]
  have ep : B * sectorProjector t * Bᴴ = P := by
    rw [e,← hr,Matrix.mul_assoc,mul_eq_one_comm.mp hb,Matrix.mul_one]
  have hcard : t.card = s.card := by
    have et := congrArg Matrix.trace ep
    rw [trace_mul_cycle, hb, Matrix.one_mul, sector_trace] at et
    unfold P at et
    rw [sector_trace] at et
    exact_mod_cast et
  exact order_joint U P P B r a hb he hr ha t hcard ep
    (fun i h => (Finset.mem_filter.mp h).2) hz

end QutritETH
end

/- OrbitCriterion.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix

namespace QutritETH
variable {L : ℕ}

theorem samples_of_reflection {ι : Type} [Fintype ι] [DecidableEq ι]
    (U P R : Full ι) (h : R = (2:ℂ) • P - 1) (hs : Samples U R) : Samples U P := by
  obtain ⟨Z,hZ⟩ := hs
  have e (X : Full ι) (hx : Commute P X) : Commute R X := by
    change R * X = X * R
    rw [h,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,hx.eq]
  exact ⟨Z,fun X Y hx px hy py => hZ X Y hx (e X px) hy (e Y py)⟩

def JointCover (U : Op L) : Prop :=
  ∃ (S : WeylSystem (Labels L) (Chain L)) (M : Labels L → Labels L)
      (r : Chain L → Labels L) (R : Op L),
    (∀ v, (S.W v)ᴴ * S.W v = 1) ∧ Uᴴ * U = 1 ∧ Rᴴ * R = 1 ∧
    (∀ v, Uᴴ * S.W (M v) * U = S.W v) ∧
    (∀ v, Rᴴ * S.W v * R = S.W (-v)) ∧
    R = (2:ℂ) • proj L 0 - 1 ∧ Covers M r

theorem ordered_of_cover (U : Op L) (hc : Commute U (proj L 0)) (h : JointCover U) :
    Nonempty (OrderedSpectrum U (proj L 0) (dim L)) := by
  obtain ⟨S,M,r,R,hu,hU,hR,hm,hr,hp,hcov⟩ := h
  have hsam := samples_of_cover S M U R hu hU hR hm hr r hcov
  exact ordered_from_samples U (chargeSector 1 L parity 0) hU hc
    (samples_of_reflection U (proj L 0) R hp hsam)

theorem orbit_criterion (F : LocalCircuitFamily 1 3)
    (hg : ∀ g, Preserves (F.gates g))
    (ha : ∀ L, 2 ≤ L → ActionData (period F L))
    (hc : ∀ L, 2 ≤ L → JointCover (period F L)) :
    HasNonclockStrongETH F parity 0 :=
  circuit_criterion F hg ha (fun L hL =>
    ordered_of_cover _ (gate_charge F hg L 0) (hc L hL))

end QutritETH
end

/- Jordan.lean -/
section
namespace QutritETH

def shift3 (a : ZMod 3) (x : Digit) : Digit := (x.1 + a*x.2,x.2)
def threeReps (j : Fin 3) : Digit := if j = 0 then (0,0) else if j = 1 then (1,0) else (0,1)
theorem short_orbits : ∀ x : Digit, ∃ a j : Fin 3,
    shift3 (a.val : ZMod 3) x = threeReps j ∨
    shift3 (a.val : ZMod 3) x = -threeReps j := by decide

variable {L : ℕ} {K : Type} [Field K]
structure NormalForm (M : Labels L → Labels L) (ζ : K) where
  E : Labels L ≃+ (Digit × K)
  step : ∀ v, E (M v) = (shift3 1 (E v).1,ζ*(E v).2)

namespace NormalForm
variable {M : Labels L → Labels L} {ζ : K} (d : NormalForm M ζ)

theorem orbit (v : Labels L) (n : ℕ) :
    d.E (M^[n] v) = (shift3 (n:ZMod 3) (d.E v).1,ζ^n*(d.E v).2) := by
  induction n with
  | zero => simp [shift3]
  | succ n ih =>
    rw [Function.iterate_succ_apply', d.step, ih]
    simp [shift3,pow_succ',mul_assoc,add_mul,add_assoc]

def projection : Labels L →+ K where
  toFun v := (d.E v).2
  map_zero' := by simp
  map_add' := by simp

theorem project (v : Labels L) : d.projection (M v) = ζ*d.projection v := by
  change (d.E (M v)).2 = _
  rw [d.step]; rfl

theorem short_kernel (v : Labels L) (hv : d.projection v = 0) :
    M (M v - v) = M v - v := by
  change (d.E v).2 = 0 at hv
  apply d.E.injective
  rw [d.step,map_sub,d.step]
  apply Prod.ext
  · apply Prod.ext <;> simp [shift3]
  · simp [hv]

include d in
theorem full_period {N : ℕ} (ho : orderOf ζ = N) (v : Labels L) :
    M^[3*N] v = v := by
  apply d.E.injective
  rw [d.orbit,Nat.mul_comm 3,pow_mul,←ho,pow_orderOf_eq_one]
  have e : (3:ZMod 3) = 0 := by decide
  simp [e,shift3]

theorem fixed_at_N {N : ℕ} (ho : orderOf ζ = N) (v : Labels L)
    (hv : (d.E v).1.2 = 0) : M^[N] v = v := by
  apply d.E.injective
  rw [d.orbit,←ho,pow_orderOf_eq_one]
  apply Prod.ext
  · apply Prod.ext <;> simp [shift3,hv]
  · simp

end NormalForm
end QutritETH
end

/- NormOrbits.lean -/
section
open Polynomial Finset

namespace QutritETH
variable {K : Type} [Field K] [Fintype K]

theorem norm_values [DecidableEq K] (Q : ℕ) (hq : 1 < Q)
    (hk : Fintype.card K = Q^2) :
    (univ.image (fun x : K => x^(Q+1))).card ≤ Q := by
  let f : K[X] := X^Q - X
  have hf : f ≠ 0 := by
    intro h
    have e := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow,natDegree_X] at e
    omega
  have sub : univ.image (fun x : K => x^(Q+1)) ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def]
    have h0 := FiniteField.pow_card x
    rw [hk] at h0
    simp only [f,eval_sub,eval_pow,eval_X]
    rw [← pow_mul, show (Q+1)*Q = Q^2+Q by ring, pow_add, h0, pow_succ',sub_self]
  apply (card_le_card sub).trans
  apply (Multiset.toFinset_card_le _).trans
  apply (card_roots' f).trans
  exact (natDegree_sub_le (X^Q : K[X]) X).trans (by rw [natDegree_X_pow,natDegree_X]; omega)

omit [Fintype K] in
theorem norm_fibre (ζ : K) (N : ℕ) (hn : 0 < N) (ho : orderOf ζ = N)
    (x y : K) (he : x^N = y^N) : ∃ k : ℕ, ζ^k * x = y := by
  classical
  by_cases hx : x = 0
  · rw [hx,zero_pow hn.ne'] at he
    exact ⟨0, by rw [hx, mul_zero,eq_zero_of_pow_eq_zero he.symm]⟩
  let f : K[X] := X^N - C 1
  have hf : f ≠ 0 := X_pow_sub_C_ne_zero hn _
  let A := (range N).image (fun k => ζ^k)
  have sub : A ⊆ f.roots.toFinset := by
    intro v hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def]
    simp only [f, eval_sub, eval_C,eval_pow,eval_X]
    rw [← pow_mul,Nat.mul_comm k N,pow_mul,← ho,pow_orderOf_eq_one,one_pow,sub_self]
  have eq : A = f.roots.toFinset := by
    apply eq_of_subset_of_card_le sub
    have inj : Set.InjOn (fun k => ζ^k) (range N) := by
      intro i hi j hj h
      exact pow_injOn_Iio_orderOf (x := ζ) (Set.mem_Iio.mpr (ho.symm ▸ mem_range.mp hi))
        (Set.mem_Iio.mpr (ho.symm ▸ mem_range.mp hj)) h
    unfold A
    rw [card_image_of_injOn inj,card_range]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans
      (le_of_eq natDegree_X_pow_sub_C))
  have mem : y/x ∈ A := by
    rw [eq, Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
    simp only [f,eval_sub,eval_C,eval_pow,eval_X,div_pow]
    rw [← he, div_self (pow_ne_zero _ hx),sub_self]
  obtain ⟨k,_,e⟩ := mem_image.mp mem
  exact ⟨k, by rw [e, div_mul_cancel₀ _ hx]⟩

end QutritETH
end

/- Cover.lean -/
section
open Finset PhysicsCommons.FloquetETH
namespace QutritETH
variable {K : Type} [Field K] {Q : ℕ}

theorem long_orbits [Fintype K] (ζ : K) (hq : 1 < Q) (hk : Fintype.card K = Q^2)
    (ho : orderOf ζ = Q+1) :
    ∃ r : Fin Q → K, ∀ x : K, ∃ j : Fin Q, ∃ k : ℕ, ζ^k*x = r j := by
  classical
  let g := fun x : K => x^(Q+1)
  let F := univ.image g
  have hc : Fintype.card F ≤ Fintype.card (Fin Q) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact norm_values Q hq hk
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hc
  have ex (a : F) : ∃ y : K, g y = a.val := by
    obtain ⟨y,_,ey⟩ := mem_image.mp a.property
    exact ⟨_,ey⟩
  choose s hs using ex
  refine ⟨Function.extend i s (fun _ => 0),?_⟩
  intro x
  let a : F := ⟨g x, mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  refine ⟨i a,?_⟩
  rw [i.injective.extend_apply]
  exact norm_fibre ζ (Q+1) (by omega) ho x (s a) (hs a).symm

variable {L : ℕ} {M : Labels L → Labels L} {ζ : K}
theorem align_times (ho : orderOf ζ = Q+1) (hp : Nat.Coprime 3 (Q+1))
    (a k : ℕ) : ∃ n : ℕ, (n : ZMod 3) = (a : ZMod 3) ∧ ζ^n = ζ^k := by
  obtain ⟨n,ha,hk⟩ := Nat.chineseRemainder hp a k
  refine ⟨n, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha,?_⟩
  rw [← pow_mod_orderOf ζ n,← pow_mod_orderOf ζ k,ho]
  exact congrArg (ζ ^ ·) hk

theorem chain_size (L : ℕ) : Fintype.card (Chain L) = 3^L := by
  unfold Chain Configuration
  rw [Fintype.card_fun,chain_card,Fintype.card_fin]

theorem normal_cover [Fintype K] (d : NormalForm M ζ) (hq : 1 < Q)
    (hk : Fintype.card K = Q^2) (ho : orderOf ζ = Q+1)
    (hp : Nat.Coprime 3 (Q+1)) (hc : 3^L = 3*Q) :
    ∃ r : Chain L → Labels L, Covers M r := by
  classical
  obtain ⟨s,hs⟩ := long_orbits ζ hq hk ho
  let f : (Fin 3 × Fin Q) ≃ Chain L := Fintype.equivOfCardEq (by
    rw [chain_size,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hc])
  let r := fun i : Chain L => d.E.symm (threeReps (f.symm i).1,s (f.symm i).2)
  have er (j : Fin 3) (t : Fin Q) : d.E (r (f (j,t))) = (threeReps j,s t) := by
    simp [r]
  refine ⟨r,?_⟩
  intro v
  obtain ⟨a,j,hj⟩ := short_orbits (d.E v).1
  rcases hj with h | h
  · obtain ⟨t,k,hk⟩ := hs (d.E v).2
    obtain ⟨n,hn,hz⟩ := align_times ho hp a.val k
    refine ⟨f (j,t),n,Or.inl (d.E.injective ?_)⟩
    rw [d.orbit,hn,h,hz,hk,er]
  · obtain ⟨t,k,hk⟩ := hs (-(d.E v).2)
    obtain ⟨n,hn,hz⟩ := align_times ho hp a.val k
    refine ⟨f (j,t),n,Or.inr (d.E.injective ?_)⟩
    rw [d.orbit,hn,h,hz,map_neg,er,← hk, mul_neg]
    simp

end QutritETH
end

/- Detection.lean -/
section
open Matrix PhysicsCommons.FloquetETH
namespace QutritETH

namespace NormalForm
variable {L N : ℕ} {K : Type} [Field K] {M : Labels L → Labels L} {ζ : K}
    (d : NormalForm M ζ)

def charge : Labels L →+ ZMod 3 where
  toFun v := (d.E v).1.2
  map_zero' := by simp
  map_add' := by simp

def e := d.E.symm ((1,0),0)
def t := d.E.symm ((0,1),0)

theorem e_nonzero : d.e ≠ 0 := by
  intro h
  have s := congrArg d.E h
  simp [e] at s

theorem e_opposite : d.e ≠ -d.e := by
  intro h
  have s := congrArg d.E h
  have he : (1:ZMod 3) ≠ -1 := by decide
  simp [e,he] at s

theorem e_orthogonal (ho : orderOf ζ = N) (hr : (N:ZMod 3) = 1)
    (hm : ∀ v w, bracket (M v) (M w) = bracket v w)
    (w : Labels L) (hw : d.charge w = 0) : bracket d.e w = 0 := by
  have shift : M^[N] d.t = d.e + d.t := by
    apply d.E.injective
    rw [d.orbit,hr,map_add]
    simp [e,t,shift3]
  have h := bracket_preserved hm d.t w N
  rw [shift,d.fixed_at_N ho w hw,bracket_add] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

variable (S : WeylSystem (Labels L) (Chain L))
    (hcomm : ∀ v w, Commute (S.W v) (S.W w) → bracket v w = 0)

include hcomm in
theorem detect_line (ho : orderOf ζ = N) (hr : (N:ZMod 3) = 1)
    (hm : ∀ v w, bracket (M v) (M w) = bracket v w) :
    Detected S M N {0,d.e,-d.e} := by
  intro v hv
  by_contra! h
  apply hv
  apply annihilator_line d.charge d.t (by simp [charge,t]) d.e d.e_nonzero
    (d.e_orthogonal ho hr hm) v
  intro w hw
  have b := hcomm _ _ (h w (d.fixed_at_N ho w hw))
  simpa only [bracket_neg,neg_eq_zero] using b

include d hcomm in
theorem detect_all (ho : orderOf ζ = N) : Detected S M (3*N) {0} := by
  intro v hv
  by_contra! h
  apply hv
  apply Finset.mem_singleton.mpr
  apply bracket_perfect
  intro w
  have b := hcomm _ _ (h w (d.full_period ho w))
  simpa only [bracket_neg,neg_eq_zero] using b

end NormalForm
end QutritETH
end

/- Commutator.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix

namespace QutritETH
variable {L : ℕ}

theorem phase_cancel (v : Labels L) {a b : ℂ} (e : a • chainW v = b • chainW v) :
    a = b := by
  have h := congrArg (fun X => (chainW v)ᴴ * X) e
  rw [Matrix.mul_smul,Matrix.mul_smul,chainW_unit] at h
  let i : Chain L := fun _ => 0
  have g := congrArg (fun X : Op L => X i i) h
  simpa using g

theorem commute_bracket (v w : Labels L) (h : Commute (chainW v) (chainW w)) :
    bracket v w = 0 := by
  have e := h.eq
  rw [chainW_prod,chainW_prod,add_comm w v,bracket_swap w v,neg_neg] at e
  have eq := chi_inj (phase_cancel _ e)
  exact (show ∀ x : ZMod 3, -x = x → x = 0 by decide) _ eq

theorem normal_add {K : Type} [Field K] (M : Labels L → Labels L)
    {ζ : K} (d : NormalForm M ζ) (v w : Labels L) : M (v+w) = M v + M w := by
  apply d.E.injective
  rw [d.step,map_add,map_add,d.step,d.step]
  apply Prod.ext
  · apply Prod.ext
    · simp [shift3]; abel
    · simp [shift3]
  · simp [mul_add]

theorem symplectic_of_covariance (U : Op L) (M : Labels L → Labels L)
    (hu : Uᴴ * U = 1)
    (hm : ∀ v, Uᴴ * chainW (M v) * U = chainW v)
    (ha : ∀ v w, M (v+w) = M v + M w)
    (v w : Labels L) : bracket (M v) (M w) = bracket v w := by
  have e : Uᴴ * (chainW (M v) * chainW (M w)) * U =
      chainW v * chainW w := by
    calc
      _ = Uᴴ * chainW (M v) * U * (Uᴴ * chainW (M w) * U) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp hu,Matrix.one_mul]
      _ = _ := by rw [hm,hm]
  rw [chainW_prod,chainW_prod,← ha,Matrix.mul_smul,Matrix.smul_mul,hm] at e
  exact neg_injective (chi_inj (phase_cancel _ e))

end QutritETH
end

/- ReductionToDynamics.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

def Dynamics (L : ℕ) (U : Op L) : Prop :=
  let Q := 3^(L-1)
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (ζ : K) (σ : K →+* K)
    (A B : Labels L → Labels L),
      Fintype.card K = Q^2 ∧ orderOf ζ = Q+1 ∧ ζ * σ ζ = 1 ∧
      Doubles A ∧ Doubles B ∧
      (∀ v, B (A v) = v → Nonempty (Cut L v)) ∧
      Nonempty (NormalForm (B ∘ A) ζ) ∧
      (∀ v, Uᴴ * chainW (B (A v)) * U = chainW v)

theorem period_arith (L : ℕ) (hL : 2 ≤ L) :
    let Q := 3^(L-1)
    1 < Q ∧ 3^L = 3*Q ∧ Nat.Coprime 3 (Q+1) ∧ ((Q+1:ℕ) : ZMod 3) = 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [show 2+n-1=n+1 by omega,show 2+n=(n+1)+1 by omega]
  dsimp only
  refine ⟨?_,pow_succ' _ _,?_,?_⟩
  · exact one_lt_pow₀ (by decide) (by omega)
  · rw [pow_succ,add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (by simp)
  · rw [pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,three_zero,mul_zero,zero_add,Nat.cast_one]

theorem physical_data {L : ℕ} (hL : 2 ≤ L) (U : Op L)
    (hu : Uᴴ * U = 1) (hP : Commute U (proj L 0))
    (hd : Dynamics L U) : ActionData U ∧ JointCover U := by
  obtain ⟨K,fk,tk,ζ,σ,A,B,hk,ho,hz,ha,hb,hcut,⟨d⟩,hm⟩ := hd
  obtain ⟨hq,hpow,hcop,hres⟩ := period_arith L hL
  have hr : Commute (parityR L) U := by
    have e : parityR L = (2:ℂ) • proj L 0 - 1 := flip_sector L
    change parityR L * U = U * parityR L
    rw [e,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.one_mul,Matrix.mul_one,hP.eq]
  have sp := symplectic_of_covariance U (B ∘ A) hu hm (normal_add _ d)
  constructor
  · exact ⟨K,fk,tk,qWeyl L,A,B,d.projection,σ,ζ,parityR L,d.e,
      chainW_unit,chainW_local,hm,ha,hb,hcut,d.short_kernel,ho,hz,d.project,hu,
      parityR_unit _,hr,parityR_flip,d.e_nonzero,d.e_opposite,chainW_double _,
      d.detect_line (qWeyl L) commute_bracket ho hres sp,
      d.detect_all (qWeyl L) commute_bracket ho⟩
  · obtain ⟨r,he⟩ := normal_cover d hq hk ho hcop hpow
    exact ⟨qWeyl L,B ∘ A,r,parityR L,chainW_unit,hu,parityR_unit _,hm,parityR_flip,
      flip_sector _,he⟩

theorem dynamical_criterion (F : LocalCircuitFamily 1 3)
    (hg : ∀ g, Preserves (F.gates g))
    (hu : ∀ L, (period F L)ᴴ * period F L = 1)
    (hd : ∀ L, 2 ≤ L → Dynamics L (period F L)) :
    HasNonclockStrongETH F parity 0 := by
  have h L hL := physical_data hL (period F L) (hu L) (gate_charge F hg L 0) (hd L hL)
  exact orbit_criterion F hg (fun L hL => (h L hL).1) (fun L hL => (h L hL).2)
end QutritETH
end

/- Placement.lean -/
section
open PhysicsCommons.FloquetETH Matrix Finset
open scoped Matrix

namespace QutritETH
variable {I J : Type} (p : I ↪ J)

def agree (x y : Configuration 3 J) := ∀ i, i ∉ Set.range p → x i = y i

theorem place_star (A : Operator 3 I) :
    (embedOperator p A)ᴴ = embedOperator p Aᴴ := by
  classical
  ext x y
  have h : (∀ i, i ∉ Set.range p → y i = x i) ↔
      (∀ i, i ∉ Set.range p → x i = y i) :=
    ⟨fun a i hi => (a i hi).symm, fun a i hi => (a i hi).symm⟩
  simp only [Matrix.conjTranspose_apply,embedOperator,h]
  split <;> simp

variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

omit [DecidableEq I] in
theorem place_one : embedOperator p (1:Operator 3 I) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y; simp [embedOperator]
  · rw [Matrix.one_apply_ne h]
    unfold embedOperator
    split
    next hout =>
      apply Matrix.one_apply_ne
      intro hxy
      apply h
      funext j
      by_cases hj : j ∈ Set.range p
      · obtain ⟨i,rfl⟩ := hj
        exact congrFun hxy i
      · exact hout j hj
    next => rfl

theorem place_mul (A B : Operator 3 I) :
    embedOperator p (A * B) = embedOperator p A * embedOperator p B := by
  classical
  ext x y
  let g : Configuration 3 I → Configuration 3 J := fun t => Function.extend p t x
  have inside (t) (i) : g t (p i) = t i := p.injective.extend_apply t x i
  have outside (t) (j) (hj : j ∉ Set.range p) : g t j = x j :=
    Function.extend_apply' _ _ _ hj
  have inj : Function.Injective g := by
    intro a b e
    funext i
    rw [← inside a i,← inside b i,e]
  rw [Matrix.mul_apply]
  unfold embedOperator
  split
  next h =>
    rw [Matrix.mul_apply]
    apply Fintype.sum_of_injective g inj
    · intro t ht
      have hn : ¬∀ j, j ∉ Set.range p → x j = t j := by
        intro ho
        apply ht
        refine ⟨fun i => t (p i),?_⟩
        funext j
        by_cases hj : j ∈ Set.range p
        · obtain ⟨i,rfl⟩ := hj; exact inside _ i
        · rw [outside _ j hj,ho j hj]
      rw [ite_eq_right hn, zero_mul]
    · intro t
      have e : (fun i => g t (p i)) = t := funext (inside t)
      rw [ite_eq_left (fun j hj => (outside t j hj).symm),
          ite_eq_left (fun j hj => (outside t j hj).trans (h j hj)),e]
  next h =>
    symm
    apply sum_eq_zero
    intro t _
    split
    next a =>
      split
      next b => exact False.elim (h fun j hj => (a j hj).trans (b j hj))
      next => rw [mul_zero]
    next => rw [zero_mul]

theorem place_unit (A : Operator 3 I) (ha : Aᴴ * A = 1) :
    (embedOperator p A)ᴴ * embedOperator p A = 1 := by
  rw [place_star,← place_mul,ha,place_one]

theorem product_unit {α : Type} (l : List α) (f : α → Operator 3 I)
    (h : ∀ i, (f i)ᴴ * f i = 1) :
    (l.map f).prodᴴ * (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.prod_cons,conjTranspose_mul]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (f a)ᴴ,h,Matrix.one_mul,ih]

theorem period_unit (F : LocalCircuitFamily 1 3) (L : ℕ) :
    (period F L)ᴴ * period F L = 1 := by
  unfold period floquetOperator
  apply product_unit
  intro layer
  apply product_unit
  intro g
  exact place_unit g.sites _ (Matrix.mem_unitaryGroup_iff'.mp (F.algebraic_unitaries g.label).2.1)

end QutritETH
end

/- BlockPlacement.lean -/
section
open PhysicsCommons.FloquetETH Matrix Finset
open scoped Classical
namespace QutritETH
variable {I J : Type} [Fintype I] [Fintype J] (p : I ↪ J)

noncomputable def outsideProd (f : J → ℂ) := ∏ j, if j ∈ Set.range p then 1 else f j

theorem split_factors (f : J → ℂ) :
    ∏ j, f j = (∏ i, f (p i)) * outsideProd p f := by
  have e : (∏ i, f (p i)) = ∏ j, if j ∈ Set.range p then f j else 1 :=
    Fintype.prod_of_injective p p.injective _ _
      (fun j hj => by simp [hj]) (fun i => by simp)
  rw [e,outsideProd,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split <;> simp

theorem outer_equal {f g : J → ℂ} (h : ∀ j, j ∉ Set.range p → f j = g j) :
    outsideProd p f = outsideProd p g := by
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ Set.range p
  · simp [hi]
  · simp [hi,h i hi]

variable [DecidableEq I] [DecidableEq J]

theorem place_covariance (A : Operator 3 I) (X Y : J → QMat)
    (out : ∀ j, j ∉ Set.range p → X j = Y j)
    (hc : A * block (X ∘ p) = block (Y ∘ p) * A) :
    embedOperator p A * block X = block Y * embedOperator p A := by
  ext x y
  let g : Configuration 3 J → Configuration 3 I → Configuration 3 J :=
    fun z t => Function.extend p t z
  have inside (z t) (i) : g z t (p i) = t i := p.injective.extend_apply t z i
  have outside (z t) (j) (hj : j ∉ Set.range p) : g z t j = z j :=
    Function.extend_apply' _ _ _ hj
  have inj (z) : Function.Injective (g z) := by
    intro a b e
    funext i
    rw [← inside z a i,← inside z b i,e]
  have missing (z t) (ht : t ∉ Set.range (g z)) : ¬∀ j, j ∉ Set.range p → z j = t j := by
    intro ho
    apply ht
    refine ⟨fun i => t (p i),?_⟩
    funext j
    by_cases hj : j ∈ Set.range p
    · obtain ⟨i,rfl⟩ := hj; exact inside _ _ i
    · rw [outside _ _ j hj,ho j hj]
  let c := outsideProd p (fun j => X j (x j) (y j))
  let u := fun i => x (p i)
  let v := fun i => y (p i)
  calc
    _ = (A * block (X ∘ p)) u v * c := by
      symm
      rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
      apply Fintype.sum_of_injective (g x) (inj x)
      · intro t ht
        rw [embedOperator,ite_eq_right (missing x t ht),zero_mul]
      · intro t
        have e : (fun i => g x t (p i)) = t := funext (inside x t)
        rw [embedOperator,ite_eq_left (fun j hj => (outside x t j hj).symm),e,
          block,block,split_factors p (fun j => X j (g x t j) (y j)),mul_assoc]
        simp only [inside,Function.comp_apply]
        exact congrArg (fun z => A u t * ((∏ i, X (p i) (t i) (v i)) * z))
          (outer_equal p (fun j hj => by rw [outside x t j hj]))
    _ = (block (Y ∘ p) * A) u v * c := by rw [hc]
    _ = _ := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
      apply Fintype.sum_of_injective (g y) (inj y)
      · intro t ht
        have e : ¬∀ j, j ∉ Set.range p → t j = y j :=
          fun h => missing y t ht (fun j hj => (h j hj).symm)
        rw [embedOperator,ite_eq_right e,mul_zero]
      · intro t
        have e : (fun i => g y t (p i)) = t := funext (inside y t)
        rw [embedOperator,ite_eq_left (outside y t),e,block,block,
          split_factors p (fun j => Y j (x j) (g y t j)),mul_right_comm]
        simp only [inside,Function.comp_apply]
        exact congrArg (fun z => ((∏ i, Y (p i) (u i) (t i)) * z) * A t v)
          (outer_equal p (fun j hj => by rw [outside y t j hj,out j hj]))
end QutritETH
end

/- Alphabet.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

noncomputable def oneGate (a : ZMod 3) : Operator 3 (Fin 1) := block (fun _ => endpoint a)

theorem one_cov (a : ZMod 3) (v : Fin 1 → Digit) :
    oneGate a * block (fun i => siteW (v i)) =
      block (fun i => siteW (endMap a (v i))) * oneGate a := by
  simp only [oneGate,block_mul,endpoint_cov]

theorem one_preserves (a : ZMod 3) : Preserves (oneGate a) := by
  apply from_inversion
  simp only [oneGate,block_mul,endpoint_inv]

theorem alg_pair (a : ZMod 3) : AlgMat (pairGate a) := by
  have hb : AlgMat basis2 := alg_block _ fun _ => alg_H3
  have hp : AlgMat (perm2 a) := by
    intro x y
    change IsAlgebraic ℚ (pair0 a x y)
    unfold pair0
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  exact (hb.mul hp).mul hb

def sixArity (l : Fin 6) := if l.val < 3 then 2 else 1

noncomputable def sixGates : GateAlphabet 3 sixArity := by
  intro l
  unfold sixArity
  split
  · exact pairGate l.val
  · exact oneGate (l.val - 3 : ℕ)

theorem six_valid (l : Fin 6) : 0 < sixArity l ∧
    sixGates l ∈ Matrix.unitaryGroup _ ℂ ∧ AlgMat (sixGates l) ∧ Preserves (sixGates l) := by
  have e (a : ZMod 3) : pairGate a ∈ Matrix.unitaryGroup _ ℂ ∧ AlgMat (pairGate a) ∧
      Preserves (pairGate a) :=
    ⟨Matrix.mem_unitaryGroup_iff'.mpr (pair_unit a),alg_pair a,from_inversion _ (pair_inv a)⟩
  have f (a : ZMod 3) : oneGate a ∈ Matrix.unitaryGroup _ ℂ ∧ AlgMat (oneGate a) ∧
      Preserves (oneGate a) :=
    ⟨Matrix.mem_unitaryGroup_iff'.mpr (block_unitary _ (fun _ => endpoint_unit a)),
      alg_block _ (fun _ => alg_endpoint a),one_preserves a⟩
  fin_cases l
  · exact ⟨by decide,e 0⟩
  · exact ⟨by decide,e 1⟩
  · exact ⟨by decide,e 2⟩
  · exact ⟨by decide,f 0⟩
  · exact ⟨by decide,f 1⟩
  · exact ⟨by decide,f 2⟩

def pairCode (a : ZMod 3) : Fin 6 := ⟨a.val,lt_trans a.val_lt (by decide)⟩
def oneCode (a : ZMod 3) : Fin 6 := ⟨a.val+3,by have := a.val_lt; omega⟩

theorem pairAr (a : ZMod 3) : sixArity (pairCode a) = 2 := by
  simp [sixArity,pairCode,a.val_lt]

theorem oneAr (a : ZMod 3) : sixArity (oneCode a) = 1 := by
  simp [sixArity,oneCode]

variable {L : ℕ}
abbrev Brick (L : ℕ) := GatePlacement 1 L sixArity
noncomputable def brickOp (g : Brick L) := embedOperator g.sites (sixGates g.label)

def twoBrick (a : ZMod 3) (p : Fin 2 ↪ Site 1 L) : Brick L :=
  ⟨pairCode a,(pairAr a).symm ▸ p⟩
def oneBrick (a : ZMod 3) (p : Fin 1 ↪ Site 1 L) : Brick L :=
  ⟨oneCode a,(oneAr a).symm ▸ p⟩

theorem twoBrick_op (a : ZMod 3) (p : Fin 2 ↪ Site 1 L) :
    brickOp (twoBrick a p) = embedOperator p (pairGate a) := by
  change Fin 3 at a
  fin_cases a <;> rfl

set_option maxHeartbeats 800000 in
theorem oneBrick_op (a : ZMod 3) (p : Fin 1 ↪ Site 1 L) :
    brickOp (oneBrick a p) = embedOperator p (oneGate a) := by
  change Fin 3 at a
  fin_cases a <;> rfl
end QutritETH
end

/- Line.lean -/
section
open PhysicsCommons.FloquetETH Matrix
namespace QutritETH
variable {L : ℕ}

def cell (i : Fin L) : Site 1 L := fun _ => i

theorem cell_at (s : Site 1 L) : cell (s 0) = s := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

def readAt (v : Labels L) (i : ℕ) : Digit := if h : i < L then v (cell ⟨i,h⟩) else 0

theorem at_cell (v : Labels L) (i : Fin L) : readAt v i.val = v (cell i) := by
  simp [readAt,i.isLt]

theorem at_site (v : Labels L) (s : Site 1 L) : readAt v (s 0).val = v s := by
  rw [at_cell,cell_at]

def pTwo (i : Fin L) (h : i.val+1 < L) : Fin 2 ↪ Site 1 L where
  toFun := fun j => cell ⟨i.val+j.val,by omega⟩
  inj' := by
    intro a b e
    have t := congrArg (fun s : Site 1 L => (s 0).val) e
    change i.val+a.val = i.val+b.val at t
    omega

def pOne (i : Fin L) : Fin 1 ↪ Site 1 L where
  toFun := fun _ => cell i
  inj' := fun _ _ _ => Subsingleton.elim _ _

abbrev Coefs := ℕ → ZMod 3

def brickAt (a : Coefs) (i : Fin L) : Brick L :=
  if h : i.val+1 < L then twoBrick (a i.val) (pTwo i h) else oneBrick (a i.val) (pOne i)

theorem two_range (a : ZMod 3) (p : Fin 2 ↪ Site 1 L) :
    Set.range (twoBrick a p).sites = Set.range p := by
  change Fin 3 at a
  fin_cases a <;> rfl
theorem one_range (a : ZMod 3) (p : Fin 1 ↪ Site 1 L) :
    Set.range (oneBrick a p).sites = Set.range p := by
  change Fin 3 at a
  fin_cases a <;> rfl

theorem covered (a : Coefs) (i : Fin L) (s : Site 1 L) :
    s ∈ Set.range (brickAt a i).sites ↔ i.val ≤ (s 0).val ∧ (s 0).val ≤ i.val+1 := by
  unfold brickAt
  by_cases h : i.val+1 < L
  · rw [dite_eq_left h,two_range]
    constructor
    · rintro ⟨j,rfl⟩
      change i.val ≤ i.val+j.val ∧ i.val+j.val ≤ i.val+1
      omega
    · rintro ⟨u,v⟩
      refine ⟨⟨(s 0).val-i.val,by omega⟩,?_⟩
      apply Eq.trans _ (cell_at s)
      apply congrArg cell
      apply Fin.ext
      exact Nat.add_sub_of_le u
  · rw [dite_eq_right h,one_range]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨le_rfl,Nat.le_succ _⟩
    · rintro ⟨u,v⟩
      have e : i = s 0 := by omega
      exact ⟨0,by change cell i = s; rw [e,cell_at]⟩

def indices (L r : ℕ) := (List.finRange L).filter fun i => i.val % 2 == r
def row (L : ℕ) (a : Coefs) (r : ℕ) := (indices L r).map (brickAt a)

theorem mem_indices (r : ℕ) (i : Fin L) : i ∈ indices L r ↔ i.val % 2 = r := by
  simp [indices]

theorem row_local (a : Coefs) (r : ℕ) :
    (row L a r).Pairwise (fun x y => Disjoint (Set.range x.sites) (Set.range y.sites)) ∧
    ∀ g ∈ row L a r, ∀ i j, latticeDistance (g.sites i) (g.sites j) ≤ 1 := by
  constructor
  · rw [row,List.pairwise_map]
    have hn : (indices L r).Nodup := (List.nodup_finRange L).filter _
    apply List.Pairwise.imp_of_mem _ hn
    intro i j hi hj hij
    apply Set.disjoint_left.mpr
    intro s hs ht
    have u := (covered a i s).mp hs
    have v := (covered a j s).mp ht
    have x := (mem_indices r i).mp hi
    have y := (mem_indices r j).mp hj
    change i ≠ j at hij
    omega
  · intro g hg u v
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    have x := (covered a i _).mp ⟨u,rfl⟩
    have y := (covered a i _).mp ⟨v,rfl⟩
    simp only [latticeDistance,Fin.sum_univ_one,Nat.dist]
    omega

def circuitWall (L : ℕ) (a : Coefs) : Circuit 1 L sixArity := [row L a 0,row L a 1]

theorem wall_local (L : ℕ) (a : Coefs) : IsLocalCircuit 1 2 (circuitWall L a) := by
  refine ⟨le_refl _,?_⟩
  intro l hl
  simp only [circuitWall,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl <;> exact row_local _ _

end QutritETH
end

/- RowAction.lean -/
section
open PhysicsCommons.FloquetETH
namespace QutritETH
variable {L : ℕ}

def leftOut (a : ZMod 3) (x y : Digit) : Digit := (y.1,y.2 - a*x.2)
def rightOut (a : ZMod 3) (x y : Digit) : Digit := (x.1 + a*y.1,x.2)

def stepAt (a : Coefs) (r : ℕ) (v : Labels L) (i : ℕ) : Digit :=
  if i%2 = r then
    if i+1 < L then leftOut (a i) (readAt v i) (readAt v (i+1))
    else endMap (a i) (readAt v i)
  else if i = 0 then readAt v 0
    else rightOut (a (i-1)) (readAt v (i-1)) (readAt v i)

def rowAct (a : Coefs) (r : ℕ) (v : Labels L) : Labels L :=
  fun s => stepAt a r v (s 0).val

theorem step_read (a : Coefs) (r : ℕ) (v : Labels L) {i : ℕ} (hi : i < L) :
    readAt (rowAct a r v) i = stepAt a r v i := by
  rw [readAt,dite_eq_left hi]; rfl

structure RowLaw (a : Coefs) (r : ℕ) (v w : Labels L) : Prop where
  edge : ∀ i, i+1 < L → i%2 = r →
    readAt w i = leftOut (a i) (readAt v i) (readAt v (i+1)) ∧
    readAt w (i+1) = rightOut (a i) (readAt v i) (readAt v (i+1))
  last : ∀ i, i+1 = L → i%2 = r → readAt w i = endMap (a i) (readAt v i)
  first : r ≠ 0 → readAt w 0 = readAt v 0

theorem step_law (a : Coefs) (r : ℕ) (v : Labels L) : RowLaw a r v (rowAct a r v) := by
  constructor
  · intro i hi hr
    rw [step_read a r _ (by omega : i < L),step_read a r _ hi]
    have h : (i+1)%2 ≠ r := by omega
    simp [stepAt,hr,hi,h]
  · intro i hi hr
    rw [step_read a r _ (by omega : i < L)]
    simp [stepAt,hr,hi]
  · intro hr
    by_cases h : 0 < L
    · rw [step_read a r _ h]
      simp [stepAt,Ne.symm hr]
    · simp [readAt,h]

theorem law_unique {a : Coefs} {r : ℕ} {v w : Labels L} (hr : r < 2)
    (h : RowLaw a r v w) : rowAct a r v = w := by
  funext s
  rw [←at_site w s]
  let i := (s 0).val
  have hi : i < L := (s 0).isLt
  change stepAt a r v i = readAt w i
  unfold stepAt
  split
  next he =>
    split
    next hg => exact (h.edge i hg he).1.symm
    next hg => exact (h.last i (by omega) he).symm
  next he =>
    split
    next hz => rw [hz,h.first (by omega)]
    next hz =>
      have t := (h.edge (i-1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at t
      exact t.symm

def other (L r i : ℕ) : ℕ :=
  if i%2 = r then (if i+1 < L then i+1 else i) else i-1

theorem other_bound (r i : ℕ) (hi : i < L) : other L r i < L := by
  unfold other
  split_ifs <;> omega

theorem other_twice (r i : ℕ) (hr : r < 2) (hi : i < L) : other L r (other L r i) = i := by
  unfold other
  split_ifs <;> omega

def partner (r : ℕ) (s : Site 1 L) : Site 1 L :=
  cell ⟨other L r (s 0).val,other_bound r _ (s 0).isLt⟩

theorem step_doubles (a : Coefs) (r : ℕ) (hr : r < 2) : Doubles (L := L) (rowAct a r) := by
  apply doubles_of_matching _ (partner r)
  intro v s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [Finset.mem_union]
  by_cases h : v s = 0
  · right
    refine Finset.mem_image.mpr ⟨partner r s,?_,?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro he
      apply hn
      have u : readAt v (s 0).val = 0 := (at_site v s).trans h
      have w : readAt v (other L r (s 0).val) = 0 :=
        (at_site v (partner r s)).trans he
      change stepAt a r v (s 0).val = 0
      unfold other at w
      unfold stepAt
      split_ifs at w ⊢ <;> simp_all [leftOut,rightOut,endMap]
    · apply Eq.trans _ (cell_at s)
      apply congrArg cell
      exact Fin.ext (other_twice _ _ hr (s 0).isLt)
  · left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
end QutritETH
end

/- Layers.lean -/
section
open PhysicsCommons.FloquetETH Matrix
namespace QutritETH
variable {L : ℕ}

def GateMoves (g : Brick L) (v w : Labels L) : Prop :=
  ∀ x y : Labels L,
    (∀ i ∈ Set.range g.sites, x i = v i ∧ y i = w i) →
    (∀ i ∉ Set.range g.sites, x i = y i) →
    brickOp g * chainW x = chainW y * brickOp g

def separated (g h : Brick L) := Disjoint (Set.range g.sites) (Set.range h.sites)

theorem layer_moves (gs : List (Brick L)) (v w : Labels L) (hd : gs.Pairwise separated)
    (hg : ∀ g ∈ gs, GateMoves g v w)
    (ho : ∀ i, (∀ g ∈ gs, i ∉ Set.range g.sites) → v i = w i) :
    (gs.map brickOp).prod * chainW v = chainW w * (gs.map brickOp).prod := by
  classical
  induction gs generalizing w with
  | nil =>
    have e : v = w := funext fun i => ho i (by simp)
    simp [e]
  | cons g gs ih =>
    obtain ⟨dis,tail⟩ := List.pairwise_cons.mp hd
    let z : Labels L := fun i => if i ∈ Set.range g.sites then v i else w i
    have h1 : brickOp g * chainW z = chainW w * brickOp g := by
      apply hg g List.mem_cons_self
      · intro i hi; exact ⟨ite_eq_left hi,rfl⟩
      · intro i hi; exact ite_eq_right hi
    have h2 : ∀ a ∈ gs, GateMoves a v z := by
      intro a ha x y hin hout
      apply hg a (List.mem_cons_of_mem _ ha) x y _ hout
      intro i hi
      have hn : i ∉ Set.range g.sites :=
        fun he => Set.disjoint_left.mp (dis a ha) he hi
      simpa only [z,ite_eq_right hn] using hin i hi
    have h3 : ∀ i, (∀ a ∈ gs, i ∉ Set.range a.sites) → v i = z i := by
      intro i hi
      by_cases h : i ∈ Set.range g.sites
      · exact (ite_eq_left h).symm
      · rw [show z i = w i from ite_eq_right h]
        apply ho i
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact h
        · exact hi a ha'
    rw [List.map_cons,List.prod_cons,Matrix.mul_assoc,ih z tail h2 h3,
      ←Matrix.mul_assoc,h1,Matrix.mul_assoc]

theorem two_moves (a : ZMod 3) (p : Fin 2 ↪ Site 1 L) (v w : Labels L)
    (h : w ∘ p = pairAction a (v ∘ p)) : GateMoves (twoBrick a p) v w := by
  have r : Set.range (twoBrick a p).sites = Set.range p := by
    change Fin 3 at a
    fin_cases a <;> rfl
  intro x y hin hout
  rw [r] at hin hout
  rw [twoBrick_op]
  have e : y ∘ p = pairAction a (x ∘ p) := by
    have f : x ∘ p = v ∘ p := funext fun i => (hin (p i) ⟨i,rfl⟩).1
    rw [f,←h]
    exact funext fun i => (hin (p i) ⟨i,rfl⟩).2
  apply place_covariance p _ (siteW ∘ x) (siteW ∘ y)
    (fun i hi => congrArg siteW (hout i hi))
  rw [Function.comp_assoc,Function.comp_assoc,e]
  exact pair_cov a _

theorem one_moves (a : ZMod 3) (p : Fin 1 ↪ Site 1 L) (v w : Labels L)
    (h : ∀ i, w (p i) = endMap a (v (p i))) : GateMoves (oneBrick a p) v w := by
  have r : Set.range (oneBrick a p).sites = Set.range p := by
    change Fin 3 at a
    fin_cases a <;> rfl
  intro x y hin hout
  rw [r] at hin hout
  rw [oneBrick_op]
  have e : y ∘ p = fun i => endMap a (x (p i)) := by
    funext i
    obtain ⟨u,t⟩ := hin (p i) ⟨i,rfl⟩
    rw [Function.comp_apply,u,t,h]
  apply place_covariance p _ (siteW ∘ x) (siteW ∘ y)
    (fun i hi => congrArg siteW (hout i hi))
  rw [Function.comp_assoc,Function.comp_assoc,e]
  exact one_cov a _
end QutritETH
end

/- WallMotion.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH
variable {L : ℕ}

theorem row_moves {a : Coefs} {r : ℕ} (hr : r < 2) {v w : Labels L}
    (h : RowLaw a r v w) :
    ((row L a r).map brickOp).prod * chainW v = chainW w * ((row L a r).map brickOp).prod := by
  apply layer_moves _ _ _ (row_local a r).1
  · intro g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    have he := (mem_indices r i).mp hi
    by_cases ht : i.val+1 < L
    · rw [brickAt,dite_eq_left ht]
      apply two_moves
      obtain ⟨x,y⟩ := h.edge i.val ht he
      have e (u : Labels L) (j : Fin 2) :
          (u ∘ pTwo i ht) j = readAt u (i.val+j.val) :=
        (at_cell u ⟨i.val+j.val,by omega⟩).symm
      funext j
      fin_cases j
      · change (w ∘ pTwo i ht) 0 = leftOut _ ((v ∘ pTwo i ht) 0) ((v ∘ pTwo i ht) 1)
        rw [e,e,e]; exact x
      · change (w ∘ pTwo i ht) 1 = rightOut _ ((v ∘ pTwo i ht) 0) ((v ∘ pTwo i ht) 1)
        rw [e,e,e]; exact y
    · rw [brickAt,dite_eq_right ht]
      apply one_moves
      intro j
      have t := h.last i.val (by omega) he
      rw [at_cell,at_cell] at t
      exact t
  · intro s hs
    have avoid (i : Fin L) (hi : i.val%2 = r) :
        ¬(i.val ≤ (s 0).val ∧ (s 0).val ≤ i.val+1) := fun t =>
      hs _ (List.mem_map.mpr ⟨i,(mem_indices _ _).mpr hi,rfl⟩) ((covered _ _ _).mpr t)
    have ne : (s 0).val%2 ≠ r := fun e => avoid (s 0) e (by omega)
    have eq : (s 0).val = 0 := by
      by_contra hn
      apply avoid ⟨(s 0).val-1,by omega⟩
      · change ((s 0).val-1)%2 = r; omega
      · change (s 0).val-1 ≤ _ ∧ _ ≤ (s 0).val-1+1; omega
    rw [←at_site v s,←at_site w s,eq,h.first (by omega)]

def wallAct (a : Coefs) (v : Labels L) := rowAct a 1 (rowAct a 0 v)

noncomputable def wallOp (L : ℕ) (a : Coefs) : Op L :=
  floquetOperator sixGates (circuitWall L a)

theorem wall_moves (a : Coefs) (v : Labels L) :
    wallOp L a * chainW v = chainW (wallAct a v) * wallOp L a := by
  let R := fun r => ((row L a r).map brickOp).prod
  have e : wallOp L a = R 1 * R 0 := by
    change R 1 * (R 0 * 1) = _
    rw [Matrix.mul_one]
  rw [e,Matrix.mul_assoc,row_moves (by decide) (step_law a 0 v),
    ←Matrix.mul_assoc,row_moves (by decide) (step_law a 1 _),Matrix.mul_assoc]
  rfl

theorem fixed_cut (a : Coefs) (hL : 2 ≤ L) (v : Labels L)
    (hv : wallAct a v = v) : Nonempty (Cut L v) := by
  let m := rowAct a 0 v
  have e : RowLaw a 0 v m := step_law _ _ _
  have o : RowLaw a 1 m v := by
    have t := step_law a 1 m
    rw [show rowAct a 1 m = v from hv] at t
    exact t
  let p := fun i => if i%2 = 0 then readAt v i else readAt m i
  let q := fun i => if i%2 = 0 then readAt m i else readAt v i
  have edge (i : ℕ) (hi : i+1 < L) :
      q i = leftOut (a i) (p i) (q (i+1)) ∧ p (i+1) = rightOut (a i) (p i) (q (i+1)) := by
    by_cases h : i%2 = 0
    · simpa only [p,q,ite_eq_left h,ite_eq_right (by omega : (i+1)%2 ≠ 0)] using e.edge i hi h
    · simpa only [p,q,ite_eq_right h,ite_eq_left (by omega : (i+1)%2 = 0)] using o.edge i hi (by omega)
  have last : q (L-1) = endMap (a (L-1)) (p (L-1)) := by
    by_cases h : (L-1)%2 = 0
    · simpa only [p,q,ite_eq_left h] using e.last (L-1) (by omega) h
    · simpa only [p,q,ite_eq_right h] using o.last (L-1) (by omega) (by omega)
  refine ⟨⟨fun i => (p i).1,fun i => (q i).1,fun i => (p i).2,fun i => (q i).2,
    a,?_,?_,congrArg Prod.fst last,congrArg Prod.snd last,?_⟩⟩
  · exact congrArg Prod.fst (o.first (by decide))
  · intro i hi
    obtain ⟨x,y⟩ := edge i hi
    have hx := congrArg Prod.fst x
    have hy := congrArg Prod.snd y
    exact ⟨hx,congrArg Prod.snd x,congrArg Prod.fst y,hy⟩
  · intro s
    change v s = p (s 0).val ∨ v s = q (s 0).val
    by_cases he : (s 0).val%2 = 0 <;> simp [p,q,he,at_site]
end QutritETH
end

/- WallCriterion.lean -/
section
open PhysicsCommons.FloquetETH Matrix
open scoped Matrix
namespace QutritETH

def RecipeOK (a : ℕ → Coefs) := Computable fun L => circuitRecipe (circuitWall L (a L))

noncomputable def family (a : ℕ → Coefs) (c : RecipeOK a) : LocalCircuitFamily 1 3 where
  gateCount := 6
  arity := sixArity
  gates := sixGates
  circuit L := circuitWall L (a L)
  radius := 1
  depth := 2
  algebraic_unitaries g := ⟨(six_valid g).1,(six_valid g).2.1,(six_valid g).2.2.1⟩
  computable_recipe := c
  local_circuit L := wall_local L _

abbrev ExtK (L : ℕ) := GaloisField 3 (2*(L-1))

def Certified (L : ℕ) (a : Coefs) : Prop :=
    ∃ ζ : ExtK L, orderOf ζ = 3^(L-1)+1 ∧ Nonempty (NormalForm (L := L) (wallAct a) ζ)

theorem wall_dynamics {L : ℕ} (hL : 2 ≤ L) (a : Coefs)
    (ha : Certified L a) (hu : (wallOp L a)ᴴ * wallOp L a = 1) : Dynamics L (wallOp L a) := by
  obtain ⟨ζ,ho,hf⟩ := ha
  let : Fintype (ExtK L) := Fintype.ofFinite _
  refine ⟨ExtK L,inferInstance,inferInstance,ζ,iterateFrobenius (ExtK L) 3 (L-1),
    rowAct a 0,rowAct a 1,?_,ho,?_,step_doubles _ _ (by decide),step_doubles _ _ (by decide),
    fixed_cut _ hL,hf,?_⟩
  · rw [← Nat.card_eq_fintype_card,GaloisField.card 3 _ (by omega),Nat.mul_comm 2,pow_mul]
  · rw [iterateFrobenius_def,←pow_succ',←ho,pow_orderOf_eq_one]
  · intro v
    change (wallOp L a)ᴴ * chainW (wallAct a v) * wallOp L a = _
    rw [Matrix.mul_assoc,← wall_moves,←Matrix.mul_assoc,hu,Matrix.one_mul]

theorem wall_criterion (a : ℕ → Coefs) (hc : RecipeOK a)
    (hn : ∀ L, 2 ≤ L → Certified L (a L)) :
    ∃ (d q m : ℕ) (F : LocalCircuitFamily d q) (charge : Fin q → ZMod m) (z : ZMod m),
      0 < d ∧ 2 ≤ q ∧ 2 ≤ m ∧ (∃ x y, charge x ≠ charge y) ∧
        HasNonclockStrongETH F charge z := by
  let F := family a hc
  refine ⟨1,3,2,F,parity,0,by decide,by decide,by decide,parity_nonconstant,?_⟩
  exact dynamical_criterion F (fun g => (six_valid g).2.2.2) (period_unit F)
    (fun L hL => wall_dynamics hL _ (hn L hL) (period_unit F L))
end QutritETH
end

/- Recipe.lean -/
section
open PhysicsCommons.FloquetETH
namespace QutritETH

abbrev Word3 := List (Fin 3)
def letters (w : Word3) : Coefs := fun i => w.getD i 0
abbrev Entry := Fin 6 × List (Fin 1 → ℕ)

def entry (L : ℕ) (w : Word3) (i : ℕ) : Entry :=
  if i+1 < L then (pairCode (letters w i),[fun _ => i,fun _ => i+1])
  else (oneCode (letters w i),[fun _ => i])

def encodeGate {L : ℕ} (g : Brick L) : Entry :=
  (g.label,List.ofFn fun i axis => ((g.sites i) axis).val)

theorem encode_two {L : ℕ} (a : ZMod 3) (i : Fin L) (h : i.val+1 < L) :
    encodeGate (twoBrick a (pTwo i h)) =
      (pairCode a,[fun _ => i.val,fun _ => i.val+1]) := by
  change Fin 3 at a
  fin_cases a <;> rfl

theorem encode_one {L : ℕ} (a : ZMod 3) (i : Fin L) :
    encodeGate (oneBrick a (pOne i)) = (oneCode a,[fun _ => i.val]) := by
  change Fin 3 at a
  fin_cases a <;> rfl

theorem encode_brick {L : ℕ} (w : Word3) (i : Fin L) :
    encodeGate (brickAt (letters w) i) = entry L w i.val := by
  by_cases hi : i.val+1 < L
  · rw [brickAt,dite_eq_left hi,encode_two,entry,ite_eq_left hi]
  · rw [brickAt,dite_eq_right hi,encode_one,entry,ite_eq_right hi]

def numericIndices (L r : ℕ) := (List.range L).filter (fun i => decide (i%2 = r))

theorem numeric_indices (L r : ℕ) : numericIndices L r = (indices L r).map Fin.val := by
  have h : (List.finRange L).map Fin.val = List.range L := by
    apply List.ext_getElem <;> simp
  unfold numericIndices
  rw [←h,List.filter_map]
  have d : (fun i : Fin L => decide (i.val%2 = r)) = (fun i => i.val%2 == r) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [indices,Function.comp_def,d]

def lines (r : ℕ) (data : ℕ × Word3) :=
  (numericIndices data.1 r).map (entry data.1 data.2)

theorem encode_lines (L r : ℕ) (w : Word3) :
    lines r (L,w) = (row L (letters w) r).map encodeGate := by
  simp [lines,numeric_indices,row,List.map_map,Function.comp_def,encode_brick]

theorem pr_indices (r : ℕ) : Primrec fun L => numericIndices L r :=
  (Primrec.listFilter (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const r))).comp Primrec.list_range

theorem pr_fixed {α : Type} [Primcodable α] (f : Fin 3 → α) : Primrec f :=
  Primrec.fin_app.comp (Primrec.const f) Primrec.id

theorem pr_axis : Primrec (fun n : ℕ => fun _ : Fin 1 => n) :=
  Primrec.fin_curry.mpr (Primrec₂.mk Primrec.fst)

theorem pr_entry : Primrec₂ (fun (data : ℕ × Word3) i => entry data.1 data.2 i) := by
  let X := (ℕ × Word3) × ℕ
  have pi : Primrec (fun x : X => x.2) := Primrec.snd
  have pj := Primrec.nat_add.comp pi (Primrec.const 1)
  have pa := (Primrec.list_getD (0 : Fin 3)).comp (Primrec.snd.comp Primrec.fst) pi
  have pp := (pr_fixed pairCode).comp pa
  have pe := (pr_fixed oneCode).comp pa
  have pt : Primrec (fun _ : X => ([] : List (Fin 1 → ℕ))) := Primrec.const _
  exact Primrec₂.mk (Primrec.ite (Primrec.nat_lt.comp pj (Primrec.fst.comp Primrec.fst))
    (pp.pair (Primrec.list_cons.comp (pr_axis.comp pi) (Primrec.list_cons.comp (pr_axis.comp pj) pt)))
    (pe.pair (Primrec.list_cons.comp (pr_axis.comp pi) pt)))

theorem pr_lines (r : ℕ) : Primrec (lines r) :=
  Primrec.list_map ((pr_indices r).comp Primrec.fst) pr_entry

theorem recipe_of_word (w : ℕ → Word3) (hw : Computable w) :
    RecipeOK (fun L => letters (w L)) := by
  have pr := Primrec.list_cons.comp (pr_lines 0)
    (Primrec.list_cons.comp (pr_lines 1) (Primrec.const []))
  apply (pr.to_comp.comp (Computable.id.pair hw)).of_eq
  intro L
  change [lines 0 (L,w L),lines 1 (L,w L)] = _
  rw [encode_lines,encode_lines]
  rfl
end QutritETH
end

/- Words.lean -/
section
open Finset
namespace QutritETH

def spanN (L : ℕ) := 3^(L-1)+1
def repeat3 (N : ℕ) (w : Word3) (i : ℕ) : ZMod 3 := letters w (i%N)

def recurrence (L : ℕ) (a : Coefs) (t : ℕ → ZMod 3) (i : ℕ) : ZMod 3 :=
  t i + t (i+2*L) + (∑ j ∈ range (L-1),
    a j * (t (i+(j+1)) + t (i+(2*L-1-j)))) + a (L-1) * t (i+L)

def periodicTest (L : ℕ) (a : Coefs) (t : ℕ → ZMod 3) : Prop :=
  t 0 = 1 ∧ recurrence L a (fun _ => 1) 0 = 0 ∧
  (∀ i < spanN L, recurrence L a t i = 0) ∧
  ∀ i < spanN L, ∀ k < spanN L, k = 0 ∨ ∑ j ∈ range (spanN L), t (i+k*j) = 0

abbrev Witness := Word3 × Word3

def candidate (L : ℕ) (w : Witness) : Prop :=
  L < 2 ∨ periodicTest L (letters w.1) (repeat3 (spanN L) w.2)

def decodeWords (n : ℕ) := (Encodable.decode (α := Witness) n).getD ([],[])

variable {X : Type} [Primcodable X]

theorem pr_sum {A : Type} [Primcodable A] [AddCommMonoid A]
    (add : Primrec₂ fun x y : A => x + y)
    {n : X → ℕ} {f : X → ℕ → A} (hn : Primrec n)
    (hf : Primrec (fun p : X × ℕ => f p.1 p.2)) :
    Primrec fun x => ∑ i ∈ range (n x), f x i := by
  let g (x : X) (p : ℕ × A) := p.2 + f x p.1
  have hg : Primrec₂ g := Primrec₂.mk (add.comp (Primrec.snd.comp Primrec.snd)
    (hf.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))))
  apply (Primrec.nat_rec' hn (Primrec.const 0) hg).of_eq
  intro x
  generalize n x = k
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,← ih]

theorem pr_all {n : X → ℕ} {p : X → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred (fun q : X × ℕ => p q.1 q.2)) :
    PrimrecPred fun x => ∀ i < n x, p x i := by
  classical
  have ht := Primrec.ite hp (Primrec.const 0) (Primrec.const (1:ℕ))
  have he := pr_sum Primrec.nat_add (f := fun x i => if p x i then 0 else 1) hn ht
  apply (Primrec.eq.comp he (Primrec.const 0)).of_eq
  intro x
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)]

theorem pr_span : Primrec spanN := by
  have h : Primrec (fun i : ℕ => (3:ℕ)^i) := by
    have e : Primrec₂ (fun (_ : ℕ) (z : ℕ × ℕ) => z.2 * 3) :=
      Primrec₂.mk (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 3))
    apply (Primrec.nat_rec' Primrec.id (Primrec.const 1) e).of_eq
    intro i
    induction i with
    | zero => simp
    | succ i ih => exact (congrArg (· * 3) ih).trans (pow_succ _ _).symm
  exact Primrec.nat_add.comp (h.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
    (Primrec.const 1)

theorem pr_fin_binary (f : Fin 3 → Fin 3 → Fin 3) : Primrec₂ f :=
  Primrec.fin_curry₁.mpr fun i => pr_fixed (f i)

scoped instance wordCodable : Primcodable (ZMod 3) := inferInstanceAs (Primcodable (Fin 3))

theorem pr_plus : Primrec₂ (fun x y : ZMod 3 => x+y) := pr_fin_binary _
theorem pr_times : Primrec₂ (fun x y : ZMod 3 => x*y) := pr_fin_binary _
theorem pr_letters : Primrec₂ letters := Primrec.list_getD (0 : Fin 3)

theorem pr_cycle {n i : X → ℕ} {w : X → Word3} (hn : Primrec n)
    (hw : Primrec w) (hi : Primrec i) : Primrec fun x => repeat3 (n x) (w x) (i x) :=
  pr_letters.comp hw (Primrec.nat_mod.comp hi hn)

end QutritETH
end

/- Wave.lean -/
section
open Finset
namespace QutritETH

variable {L N : ℕ} {K : Type} [Field K]

theorem geo_zero {x : K} (hx : x^N = 1) (hne : x ≠ 1) :
    (∑ i ∈ range N, x^i) = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul,hx,sub_self,zero_mul]

theorem root_pow_ne {x : K} (h : orderOf x = N) {i : ℕ} (hi : 0 < i) (hb : i < N) :
    x^i ≠ 1 := by
  intro he
  have d := orderOf_dvd_of_pow_eq_one he
  rw [h] at d
  exact (Nat.not_le.mpr hb) (Nat.le_of_dvd hi d)

theorem span_pos (L : ℕ) : 0 < spanN L := Nat.succ_pos _
theorem span_big (L : ℕ) : 1 < spanN L := by unfold spanN; have := pow_pos (by decide : 0 < 3) (L-1); omega

theorem span_cast (hL : 2 ≤ L) (K : Type) [Field K] [Algebra (ZMod 3) K] :
    (spanN L : K) = 1 := by
  have h : (spanN L : ZMod 3) = 1 := (period_arith L hL).2.2.2
  simpa only [map_natCast,map_one] using congrArg (algebraMap (ZMod 3) K) h

variable [Algebra (ZMod 3) K]

def mode (L : ℕ) (a : Coefs) (z : K) : K :=
  1 + z^(2*L) + (∑ j ∈ range (L-1),
    (algebraMap (ZMod 3) K (a j)) * (z^(j+1) + z^(2*L-1-j))) +
    algebraMap (ZMod 3) K (a (L-1)) * z^L

theorem mode_at_one (L : ℕ) (a : Coefs) :
    mode L a (1:ZMod 3) = recurrence L a (fun _ => 1) 0 := by
  simp [mode,recurrence]

theorem extractor (K : Type) [Field K] [Algebra (ZMod 3) K] :
    ∃ l : K →ₗ[ZMod 3] ZMod 3, l 1 = 1 := by
  let f := Algebra.linearMap (ZMod 3) K
  have hf : Function.Injective f := (algebraMap (ZMod 3) K).injective
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨l,by simpa [f] using LinearMap.congr_fun hl 1⟩

theorem recurrence_mode (L : ℕ) (a : Coefs) (z : K) (hz : mode L a z = 0)
    (l : K →ₗ[ZMod 3] ZMod 3) (u : K) (i : ℕ) :
    recurrence L a (fun n => l (z^n * u)) i = 0 := by
  have h := congrArg (fun b => l (b * (z^i*u))) hz
  have aux (x : ZMod 3) (y : K) : l (algebraMap (ZMod 3) K x * y) = x * l y := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  simp only [mode,zero_mul,map_zero,add_mul,one_mul,Finset.sum_mul,map_add,map_sum] at h
  simp only [recurrence,pow_add z i]
  have e (j : ℕ) : z^i * z^j * u = z^j * (z^i*u) := by ring
  simp only [e]
  simp only [mul_assoc,aux,add_mul,map_add] at h
  exact h

theorem samples_cancel (z : K) (ho : orderOf z = N)
    (l : K →ₗ[ZMod 3] ZMod 3) (i k : ℕ) (hk : 0 < k) (hb : k < N) :
    ∑ j ∈ range N, l (z^(i+k*j)) = 0 := by
  have hz : (z^k)^N = 1 := by
    rw [←pow_mul,mul_comm,pow_mul,←ho,pow_orderOf_eq_one,one_pow]
  simp only [←map_sum,pow_add,pow_mul,←Finset.mul_sum,geo_zero hz (root_pow_ne ho hk hb),
    mul_zero,map_zero]

end QutritETH
end

/- Signal.lean -/
section
open Finset
namespace QutritETH
variable {K : Type} [Field K] [Algebra (ZMod 3) K]

def signal (z : K) (l : K →ₗ[ZMod 3] ZMod 3) (w : Digit × K) (n : ℕ) : ZMod 3 :=
  w.1.1 + (n:ZMod 3) * w.1.2 + l (z^n*w.2)

def evolve (z : K) (w : Digit × K) : Digit × K := (shift3 1 w.1,z*w.2)

theorem signal_step (z : K) (l : K →ₗ[ZMod 3] ZMod 3) (w : Digit × K) (n : ℕ) :
    signal z l (evolve z w) n = signal z l w (n+1) := by
  simp only [signal,evolve,shift3,one_mul,Nat.cast_add,Nat.cast_one,pow_succ,mul_assoc]
  ring

theorem signal_add (z : K) (l : K →ₗ[ZMod 3] ZMod 3) (v w : Digit × K) (n : ℕ) :
    signal z l (v+w) n = signal z l v n + signal z l w n := by
  simp only [signal,Prod.fst_add,Prod.snd_add,mul_add,map_add]
  ring

theorem ramp_rec {L : ℕ} (hL : 2 ≤ L) (a : Coefs)
    (hu : mode L a (1:ZMod 3) = 0) (x y : ZMod 3) (i : ℕ) :
    recurrence L a (fun j => x+(j:ZMod 3)*y) i = 0 := by
  rw [mode_at_one] at hu
  let b := x + ((i+L:ℕ):ZMod 3)*y
  have e (k j : ℕ) (hk : k+j = 2*L) :
      x+((i+k:ℕ):ZMod 3)*y + (x+((i+j:ℕ):ZMod 3)*y) = (1+1)*b := by
    have hc : (k:ZMod 3)+j = 2*(L:ZMod 3) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n : ZMod 3)) hk
    unfold b
    push_cast
    linear_combination y*hc
  have f : ∑ j ∈ range (L-1), a j * ((x+((i+(j+1):ℕ):ZMod 3)*y) +
      (x+((i+(2*L-1-j):ℕ):ZMod 3)*y)) =
      ∑ j ∈ range (L-1), a j * ((1+1)*b) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [e (j+1) (2*L-1-j) (by omega)]
  have g := e 0 (2*L) (by omega)
  rw [Nat.add_zero] at g
  unfold recurrence
  rw [f,g]
  have t := congrArg (· * b) hu
  simp only [recurrence,add_mul,Finset.sum_mul,mul_assoc,zero_mul] at t
  simpa only [add_mul,one_mul] using t

theorem signal_rec {L : ℕ} (hL : 2 ≤ L) (a : Coefs)
    (hu : mode L a (1:ZMod 3) = 0) (z : K) (hz : mode L a z = 0)
    (l : K →ₗ[ZMod 3] ZMod 3) (w : Digit × K) (i : ℕ) :
    recurrence L a (signal z l w) i = 0 := by
  have e (t u : Coefs) : recurrence L a (fun i => t i + u i) i =
      recurrence L a t i + recurrence L a u i := by
    simp only [recurrence,mul_add,sum_add_distrib]
    abel
  exact (e (fun n => w.1.1+(n:ZMod 3)*w.1.2) (fun n => l (z^n*w.2))).trans
    (by rw [ramp_rec hL a hu,recurrence_mode L a z hz,zero_add])
end QutritETH
end

/- Observe.lean -/
section
open Finset
namespace QutritETH

variable {L : ℕ}

theorem obs_long (hL : 2 ≤ L) (z : ExtK L) (ho : orderOf z = spanN L)
    (l : ExtK L →ₗ[ZMod 3] ZMod 3) (hl : l 1 = 1)
    (u : ExtK L) (hu : ∀ n : ℕ, l (z^n*u) = 0) : u = 0 := by
  have hd := full_degree (n := L-1) (by omega) z ho
  let d := (minpoly (ZMod 3) z).natDegree
  have hd' : d = 2*(L-1) := hd
  have hp : 0 < d := by omega
  let _ : Nonempty (Fin d) := ⟨⟨0,hp⟩⟩
  let f : ExtK L →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun x => l (x*u)
      map_add' := fun x y => by rw [add_mul,map_add]
      map_smul' := fun c x => by simp only [smul_mul_assoc,map_smul,RingHom.id_apply] }
  have hli : LinearIndependent (ZMod 3) (fun i : Fin d => z^i.val) :=
    linearIndependent_pow (K := ZMod 3) z
  have hcard : Fintype.card (Fin d) = Module.finrank (ZMod 3) (ExtK L) := by
    rw [Fintype.card_fin,hd',GaloisField.finrank 3 (by omega)]
  have hker : ⊤ ≤ LinearMap.ker f := by
    rw [←hli.span_eq_top_of_card_eq_finrank hcard]
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact hu i.val
  by_contra hne
  have e : l (u⁻¹*u) = 0 := hker (show u⁻¹ ∈ (⊤ : Submodule (ZMod 3) (ExtK L)) from trivial)
  rw [inv_mul_cancel₀ hne,hl] at e
  exact one_ne_zero e

theorem obs_signal (hL : 2 ≤ L) (z : ExtK L) (ho : orderOf z = spanN L)
    (l : ExtK L →ₗ[ZMod 3] ZMod 3) (hl : l 1 = 1) (w : Digit × ExtK L) (b : ℕ)
    (h : ∀ n, signal z l w (b+n) = 0) : w = 0 := by
  have hp : z^(spanN L) = 1 := by rw [←ho,pow_orderOf_eq_one]
  have hz : z ≠ 0 := by
    intro he
    rw [he,zero_pow (span_pos L).ne'] at hp
    exact zero_ne_one hp
  have hz1 : z ≠ 1 := by simpa using root_pow_ne ho (by decide : 0 < 1) (span_big L)
  have hs : (spanN L : ZMod 3) = 1 := (period_arith L hL).2.2.2
  have a := h 0
  have c := h (spanN L)
  simp only [signal,Nat.add_zero,Nat.cast_add,hs,pow_add,hp,mul_one] at a c
  have hy : w.1.2 = 0 := by linear_combination c - a
  have hw : (z^b*(z-1))*w.2 = 0 := by
    apply obs_long hL z ho l hl
    intro n
    have j := h n
    have k := h (n+1)
    simp only [signal,hy,mul_zero,add_zero] at j k
    rw [show z^n * (z^b*(z-1)*w.2) = z^(b+(n+1))*w.2-z^(b+n)*w.2 by
      simp only [pow_add,pow_one]; ring,map_sub]
    linear_combination k-j
  have hu := (mul_eq_zero.mp hw).resolve_left
    (mul_ne_zero (pow_ne_zero _ hz) (sub_ne_zero.mpr hz1))
  have hx : w.1.1 = 0 := by simpa [hy,hu] using a
  exact Prod.ext (Prod.ext hx hy) hu
end QutritETH
end

/- Sweep.lean -/
section
open Finset
namespace QutritETH

def sweepX (L : ℕ) (a t : Coefs) (i k : ℕ) :=
  -t (k+(L-1-i)) - ∑ j ∈ range i, a j * t (k+(L-i+j))

def sweepZ (L : ℕ) (t : Coefs) (i k : ℕ) := t (k+(2*L-1-i))

def pre (L : ℕ) (a t : Coefs) (i k : ℕ) : Digit :=
  (sweepX L a t i k,sweepZ L t i k)

def post (L : ℕ) (a t : Coefs) (i k : ℕ) : Digit :=
  (-t (k+L),sweepX L a t (L-1) k - ∑ j ∈ Ico i L, a j * sweepZ L t j k)

variable {L : ℕ} (a t : Coefs)

theorem sweep_edge {i : ℕ} (hi : i+1 < L) (k : ℕ) :
    post L a t i k = leftOut (a i) (pre L a t i k) (post L a t (i+1) k) ∧
    pre L a t (i+1) (k+1) = rightOut (a i) (pre L a t i k) (post L a t (i+1) k) := by
  constructor
  · unfold post leftOut pre
    simp only [sum_eq_sum_Ico_succ_bot (show i < L by omega)]
    congr 1
    abel
  · apply Prod.ext
    · change sweepX L a t (i+1) (k+1) = sweepX L a t i k + a i * -t (k+L)
      have h (j : ℕ) : k+1+(L-(i+1)+j) = k+(L-i+j) := by omega
      unfold sweepX
      rw [sum_range_succ]
      simp only [h,show k+1+(L-1-(i+1)) = k+(L-1-i) by omega,
        show k+(L-i+i) = k+L by omega,mul_neg]
      abel
    · change sweepZ L t (i+1) (k+1) = sweepZ L t i k
      unfold sweepZ
      congr 1
      omega

theorem sweep_last {i : ℕ} (hi : i+1 = L) (k : ℕ) :
    post L a t i k = endMap (a i) (pre L a t i k) := by
  have e : 2*L-1-i = L := by omega
  have j : L-1 = i := by omega
  simp only [post,pre,endMap,j,sum_eq_sum_Ico_succ_bot (show i < L by omega),
      sweepZ,e,hi,Ico_self,sum_empty,add_zero]

theorem sweep_left (hL : 2 ≤ L) (ht : ∀ k, recurrence L a t k = 0) (k : ℕ) :
    pre L a t 0 (k+1) = post L a t 0 k := by
  have e : (∑ j ∈ Ico 0 L, a j * sweepZ L t j k) =
      (∑ j ∈ range (L-1), a j * sweepZ L t j k) + a (L-1) * t (k+L) := by
    rw [Nat.Ico_zero_eq_range, ←show L-1+1 = L by omega, sum_range_succ]
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ L),sweepZ,show 2*L-1-(L-1) = L by omega]
  apply Prod.ext
  · change sweepX L a t 0 (k+1) = -t (k+L)
    simp [sweepX,show k+1+(L-1) = k+L by omega]
  · change sweepZ L t 0 (k+1) = sweepX L a t (L-1) k -
      ∑ j ∈ Ico 0 L, a j * sweepZ L t j k
    rw [e]
    have h := ht k
    simp only [recurrence,mul_add,sum_add_distrib] at h
    simp only [sweepZ,sweepX,Nat.sub_zero,show k+1+(2*L-1) = k+2*L by omega,
      Nat.sub_self,Nat.add_zero,show L-(L-1) = 1 by omega, Nat.add_comm 1]
    linear_combination h
end QutritETH
end

/- Stagger.lean -/
section
open PhysicsCommons.FloquetETH Finset
namespace QutritETH

def firstSlice (L : ℕ) (a t : Coefs) (k i : ℕ) :=
  if i%2 = 0 then pre L a t i (k+i/2) else post L a t i (k+i/2)

def nextSlice (L : ℕ) (a t : Coefs) (k i : ℕ) :=
  if i%2 = 0 then post L a t i (k+i/2) else pre L a t i (k+i/2+1)

def frame (L : ℕ) (a t : Coefs) (k : ℕ) : Labels L :=
  fun s => firstSlice L a t k (s 0).val

def middleFrame (L : ℕ) (a t : Coefs) (k : ℕ) : Labels L :=
  fun s => nextSlice L a t k (s 0).val

variable {L : ℕ} (a t : Coefs) (k : ℕ)

theorem read_frame {i : ℕ} (hi : i < L) :
    readAt (frame L a t k) i = firstSlice L a t k i := by
  rw [readAt,dite_eq_left hi]; rfl

theorem read_middle {i : ℕ} (hi : i < L) :
    readAt (middleFrame L a t k) i = nextSlice L a t k i := by
  rw [readAt,dite_eq_left hi]; rfl

theorem first_move (L : ℕ) :
    rowAct a 0 (frame L a t k) = middleFrame L a t k := by
  apply law_unique (by decide)
  constructor
  · intro i hi he
    have ho : (i+1)%2 ≠ 0 := by omega
    have hm : (i+1)/2 = i/2 := by omega
    rw [read_middle a t k (by omega : i < L),read_middle _ _ _ hi,
      read_frame a t k (by omega : i < L),read_frame _ _ _ hi]
    simp only [firstSlice,nextSlice,ite_eq_left he,ite_eq_right ho,hm]
    exact sweep_edge a t hi (k+i/2)
  · intro i hi he
    rw [read_middle a t k (by omega : i < L),read_frame a t k (by omega : i < L)]
    simp only [firstSlice,nextSlice,ite_eq_left he]
    exact sweep_last a t hi _
  · exact fun h => False.elim (h rfl)

theorem second_move (hL : 2 ≤ L) (ht : ∀ k, recurrence L a t k = 0) :
    rowAct a 1 (middleFrame L a t k) = frame L a t (k+1) := by
  apply law_unique (by decide)
  constructor
  · intro i hi he
    have ho : (i+1)%2 = 0 := by omega
    have hn : i%2 ≠ 0 := by omega
    rw [read_frame a t (k+1) (by omega : i < L),read_frame _ _ _ hi,
      read_middle a t k (by omega : i < L),read_middle _ _ _ hi]
    simp only [firstSlice,nextSlice,ite_eq_right hn,ite_eq_left ho]
    rw [show k+1+i/2 = k+i/2+1 by omega,show k+(i+1)/2 = k+i/2+1 by omega,
      show k+1+(i+1)/2 = k+i/2+1+1 by omega]
    exact sweep_edge a t hi (k+i/2+1)
  · intro i hi he
    rw [read_frame a t (k+1) (by omega : i < L),read_middle a t k (by omega : i < L)]
    simp only [firstSlice,nextSlice,ite_eq_right (by omega : i%2 ≠ 0)]
    rw [show k+1+i/2 = k+i/2+1 by omega]
    exact sweep_last a t hi _
  · intro _
    rw [read_frame a t (k+1) (by omega : 0 < L),read_middle a t k (by omega : 0 < L)]
    exact sweep_left a t hL ht k

theorem frame_period (hL : 2 ≤ L) (ht : ∀ k, recurrence L a t k = 0) :
    wallAct a (frame L a t k) = frame L a t (k+1) := by
  rw [wallAct,first_move,second_move a t k hL ht]

theorem frame_zero_obs (hL : 2 ≤ L) (ht : ∀ k, recurrence L a t k = 0)
    (he : frame L a t 0 = 0) (n : ℕ) : t (2*L-1+n) = 0 := by
  have e : ∀ m, frame L a t m = 0 := by
    intro m
    induction m with
    | zero => exact he
    | succ m ih =>
      rw [←frame_period a t m hL ht,ih]
      have f (r : ℕ) : rowAct a r (0:Labels L) = 0 := by
        funext s
        have h (i : ℕ) : readAt (0:Labels L) i = 0 := by
          unfold readAt
          split <;> rfl
        unfold rowAct stepAt
        have dz : (0 : Digit) = (0,0) := rfl
        split_ifs <;> simp [h,leftOut,rightOut,endMap,dz]
      rw [wallAct,f,f]
  let s : Site 1 L := cell ⟨0,by omega⟩
  have v := congrArg Prod.snd (congrFun (e n) s)
  change (firstSlice L a t n 0).2 = (0:ZMod 3) at v
  simp [firstSlice,pre,sweepZ] at v
  rwa [Nat.add_comm]
end QutritETH
end

/- Frames.lean -/
section
open PhysicsCommons.FloquetETH Finset
namespace QutritETH

variable (L : ℕ) (a t u : Coefs)

theorem sweepX_add (i k : ℕ) :
    sweepX L a (t+u) i k = sweepX L a t i k + sweepX L a u i k := by
  simp only [sweepX,Pi.add_apply,mul_add,sum_add_distrib]
  abel

theorem pre_add (i k : ℕ) : pre L a (t+u) i k = pre L a t i k + pre L a u i k := by
  rw [pre,pre,pre,sweepX_add]
  rfl

theorem post_add (i k : ℕ) : post L a (t+u) i k = post L a t i k + post L a u i k := by
  apply Prod.ext <;>
    simp only [post,sweepX_add,sweepZ,Pi.add_apply,mul_add,sum_add_distrib,Prod.fst_add,
      Prod.snd_add] <;> abel

theorem frame_add (k : ℕ) :
    frame L a (t+u) k = frame L a t k + frame L a u k := by
  funext s
  simp only [frame,firstSlice,Pi.add_apply,pre_add,post_add]
  split <;> rfl

def advance (v : Coefs) (j : ℕ) := v (j+1)
theorem advanceX (i k : ℕ) :
    sweepX L a (advance t) i k = sweepX L a t i (k+1) := by
  have h (n : ℕ) : k+n+1=k+1+n := by omega
  simp only [sweepX,advance,h]

theorem advanceZ (i k : ℕ) :
    sweepZ L (advance t) i k = sweepZ L t i (k+1) := by
  unfold sweepZ advance
  congr 1
  omega

theorem frame_shift (k : ℕ) : frame L a (advance t) k = frame L a t (k+1) := by
  have p (i j : ℕ) : pre L a (advance t) i j = pre L a t i (j+1) := by
    rw [pre,pre,advanceX,advanceZ]
  have q (i j : ℕ) : post L a (advance t) i j = post L a t i (j+1) := by
    simp only [post,advanceX,advanceZ]
    rw [advance,show j+L+1=j+1+L by omega]
  funext s
  simp only [frame,firstSlice,p,q,show k+(s 0).val/2+1 = k+1+(s 0).val/2 by omega]

variable {K : Type} [Field K] [Algebra (ZMod 3) K]

def synth (z : K) (l : K →ₗ[ZMod 3] ZMod 3) : Digit × K →+ Labels L where
  toFun w := frame L a (signal z l w) 0
  map_zero' := by
    funext s
    have dz : (0 : Digit) = (0,0) := rfl
    simp [frame,firstSlice,pre,post,sweepX,sweepZ,signal,dz]
  map_add' := by
    intro v w
    rw [show signal z l (v+w) = signal z l v + signal z l w from
      funext (signal_add z l v w),frame_add]

theorem synth_step (hL : 2 ≤ L) (hu : mode L a (1:ZMod 3) = 0)
    (z : K) (hz : mode L a z = 0)
    (l : K →ₗ[ZMod 3] ZMod 3) (w : Digit × K) :
    wallAct a (synth L a z l w) = synth L a z l (evolve z w) := by
  change wallAct a (frame L a (signal z l w) 0) = frame L a (signal z l (evolve z w)) 0
  rw [frame_period _ _ _ hL (signal_rec hL a hu z hz l w),
    show signal z l (evolve z w) = advance (signal z l w) from funext (signal_step z l w),
    frame_shift]
end QutritETH
end

/- Frequency.lean -/
section
open Finset
namespace QutritETH
variable {K : Type} [Field K] [Algebra (ZMod 3) K]
variable {N : ℕ}
noncomputable def freq (N : ℕ) (z : K) (t : Coefs) :=
  ∑ i ∈ range N, algebraMap (ZMod 3) K (t i) * z⁻¹^i

theorem has_frequency (g : K) (ho : orderOf g = N)
    (hn : 0 < N) (hc : (N : K) = 1) (t : Coefs) (ht : t 0 = 1) :
    ∃ z : K, z^N = 1 ∧ freq N z t ≠ 0 := by
  have hg : g^N = 1 := by rw [←ho,pow_orderOf_eq_one]
  have e : ∑ k ∈ range N, freq N (g^k) t = 1 := by
    unfold freq
    rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp [ht,hc]
    · intro i hi hnz
      have u : (g^i)⁻¹^N = 1 := by
        rw [inv_pow,←pow_mul,mul_comm,pow_mul,hg,one_pow,inv_one]
      have v : (g^i)⁻¹ ≠ 1 := inv_ne_one.mpr
        (root_pow_ne ho (Nat.pos_of_ne_zero hnz) (mem_range.mp hi))
      have f (k : ℕ) : (g^k)⁻¹^i = (g^i)⁻¹^k := by
        rw [inv_pow,inv_pow,←pow_mul,←pow_mul,mul_comm]
      simp only [f,←Finset.mul_sum,geo_zero u v,mul_zero]
  by_contra! h
  have e0 : ∑ k ∈ range N, freq N (g^k) t = 0 := by
    apply sum_eq_zero
    intro k _
    apply h
    rw [←pow_mul,mul_comm,pow_mul,hg,one_pow]
  exact one_ne_zero (e.symm.trans e0)

omit [Algebra (ZMod 3) K] in
theorem cycle_sum (f : ℕ → K) (h : f N = f 0) :
    (∑ i ∈ range N, f (i+1)) = ∑ i ∈ range N, f i := by
  have e := (sum_range_succ' f N).symm.trans (sum_range_succ f N)
  rw [h] at e
  exact add_right_cancel e

theorem freq_shift {z : K} (hn : 0 < N) (hz : z^N = 1)
    (t : Coefs) (ht : ∀ i, t (i+N) = t i) (k : ℕ) :
    freq N z (fun i => t (i+k)) = z^k * freq N z t := by
  have hne : z ≠ 0 := by
    intro he
    rw [he,zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  induction k with
  | zero => simp
  | succ k ih =>
    let f := fun i : ℕ => algebraMap (ZMod 3) K (t (i+k)) * z⁻¹^i
    have e : f N = f 0 := by simp [f,Nat.add_comm N k,ht,inv_pow,hz]
    have g : freq N z (fun i => t (i+k)) = ∑ i ∈ range N, f (i+1) := (cycle_sum f e).symm
    rw [pow_succ',mul_assoc,←ih,g,Finset.mul_sum,freq]
    apply sum_congr rfl
    intro i _
    unfold f
    rw [show i+(k+1) = i+1+k by omega,pow_succ]
    field_simp

theorem freq_primitive {z : K} (hn : 0 < N) (hz : z^N = 1)
    (hc : (N:K) = 1) (t : Coefs) (ht : ∀ i, t (i+N) = t i)
    (he : freq N z t ≠ 0)
    (htest : ∀ i < N, ∀ k < N, k = 0 ∨ ∑ j ∈ range N, t (i+k*j) = 0) :
    orderOf z = N := by
  have hd := orderOf_dvd_of_pow_eq_one hz
  have hp := Nat.pos_of_dvd_of_pos hd hn
  by_contra hne
  have hb := lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne
  let k := orderOf z
  have e : (∑ j ∈ range N, freq N z (fun i => t (i+k*j))) = 0 := by
    unfold freq
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [←Finset.sum_mul,←map_sum,(htest i (mem_range.mp hi) k hb).resolve_left hp.ne',
        map_zero,zero_mul]
  have hz' : z^k = 1 := pow_orderOf_eq_one z
  simp only [freq_shift hn hz t ht,pow_mul,hz',one_pow,one_mul,sum_const,card_range,
    nsmul_eq_mul,hc] at e
  exact he e
end QutritETH
end

/- FrequencyRoot.lean -/
section
open Finset
namespace QutritETH
variable {K : Type} [Field K] [Algebra (ZMod 3) K] {N L : ℕ}

theorem freq_add (N : ℕ) (z : K) (t u : Coefs) :
    freq N z (fun i => t i + u i) = freq N z t + freq N z u := by
  simp only [freq,map_add,add_mul,sum_add_distrib]

theorem freq_scale (N : ℕ) (z : K) (c : ZMod 3) (t : Coefs) :
    freq N z (fun i => c*t i) = algebraMap (ZMod 3) K c * freq N z t := by
  simp only [freq,map_mul,mul_assoc,mul_sum]

theorem freq_sum (N : ℕ) (z : K) (s : Finset ℕ) (t : ℕ → Coefs) :
    freq N z (fun i => ∑ j ∈ s, t j i) = ∑ j ∈ s, freq N z (t j) := by
  simp only [freq,map_sum,sum_mul]
  rw [sum_comm]

theorem freq_mode {z : K} (hn : 0 < N) (hz : z^N = 1) (a t : Coefs)
    (ht : ∀ i, t (i+N) = t i) (he : freq N z t ≠ 0)
    (h : ∀ i < N, recurrence L a t i = 0) : mode L a z = 0 := by
  have e : freq N z (recurrence L a t) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [h i (mem_range.mp hi),map_zero,zero_mul]
  apply mul_right_cancel₀ he
  rw [zero_mul,← e]
  unfold recurrence mode
  simp only [freq_add,freq_scale,freq_sum,freq_shift hn hz t ht,add_mul,
    one_mul,Finset.sum_mul,mul_assoc]

theorem good_word (hL : 2 ≤ L) (w : Witness) (h : candidate L w) :
    ∃ z : ExtK L, orderOf z = spanN L ∧ mode L (letters w.1) (1:ZMod 3) = 0 ∧
      mode L (letters w.1) z = 0 := by
  obtain ⟨u,v,x,y⟩ := h.resolve_left (by omega)
  let t := repeat3 (spanN L) w.2
  have ht (i : ℕ) : t (i+spanN L) = t i := by simp [t,repeat3]
  obtain ⟨g,hg,_,_⟩ := field_generator (L-1) (by omega)
  have c := span_cast hL (ExtK L)
  obtain ⟨z,hz,he⟩ := has_frequency g hg (span_pos L) c t u
  exact ⟨z,freq_primitive (span_pos L) hz c t ht he y,(mode_at_one _ _).trans v,
    freq_mode (span_pos L) hz _ t ht he x⟩
end QutritETH
end

/- Shape.lean -/
section
open Polynomial Finset
namespace QutritETH

theorem fold_range {A : Type} [AddCommMonoid A] (f : ℕ → A) {L : ℕ} (hL : 2 ≤ L) :
    ∑ i ∈ range (2*L+1), f i =
      f 0 + f (2*L) + ∑ j ∈ range (L-1), (f (j+1) + f (2*L-1-j)) + f L := by
  have tail : ∑ i ∈ range (L-1), f (L+1+i) = ∑ j ∈ range (L-1), f (2*L-1-j) := by
    rw [←sum_range_reflect (fun i => f (L+1+i))]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 1
    omega
  have split : ∑ i ∈ range (2*L), f i =
      (∑ i ∈ range (L+1), f i) + ∑ i ∈ range (L-1), f (L+1+i) := by
    rw [←sum_range_add,show L+1+(L-1) = 2*L by omega]
  have start : ∑ i ∈ range L, f i = ∑ i ∈ range (L-1), f (i+1) + f 0 := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ L)] using sum_range_succ' f (L-1)
  rw [sum_range_succ,split,tail,sum_range_succ,start,sum_add_distrib]
  abel

theorem fold_mode {L : ℕ} (hL : 2 ≤ L) {p : Polynomial (ZMod 3)}
    (hm : p.Monic) (hd : p.natDegree = 2*L) (hr : p.reverse = p)
    {a : Coefs} (ha : ∀ j < L, a j = p.coeff (j+1))
    {K : Type} [Field K] [Algebra (ZMod 3) K] (z : K) :
    aeval z p = mode L a z := by
  have symm (j : ℕ) (hj : j ≤ 2*L) : p.coeff (2*L-j) = p.coeff j := by
    have e := coeff_reverse p j
    rw [hr,hd,revAt_le hj] at e
    exact e.symm
  have top : p.coeff (2*L) = 1 := by rw [←hd]; exact hm.leadingCoeff
  have bot : p.coeff 0 = 1 := by simpa using ((symm 0 (by omega)).symm.trans (by simpa using top))
  have middle : a (L-1) = p.coeff L := by
    rw [ha _ (by omega),Nat.sub_add_cancel (by omega : 1 ≤ L)]
  rw [aeval_eq_sum_range,hd,fold_range _ hL,mode,top,bot,pow_zero,one_smul,one_smul,
    middle,Algebra.smul_def]
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [ha _ (by omega),show 2*L-1-j = 2*L-(j+1) by omega,symm _ (by omega),
      Algebra.smul_def,Algebra.smul_def,mul_add]

theorem rev_linear :
    ((X - 1) : Polynomial (ZMod 3)).reverse = -(X - 1) := by
  have e : ((X-1) : Polynomial (ZMod 3)).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1:ZMod 3)
  ext i
  rw [coeff_reverse,e]
  by_cases hi : i ≤ 1
  · rw [revAt_le hi]
    interval_cases i <;> simp [coeff_sub,coeff_one]
  · rw [revAt_eq_self_of_lt (by omega : 1 < i),coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_neg,coeff_eq_zero_of_natDegree_lt (by omega),neg_zero]

theorem exists_modes {L : ℕ} (hL : 2 ≤ L) :
    ∃ (a : Coefs) (z : ExtK L), orderOf z = spanN L ∧ mode L a (1:ZMod 3) = 0 ∧
      mode L a z = 0 := by
  obtain ⟨h,z,hm,_,hd,hr,_,_,hz,ho⟩ := exists_reciprocal (L-1) (by omega)
  let b : Polynomial (ZMod 3) := X-1
  have bm : b.Monic := by simpa [b] using monic_X_sub_C (1:ZMod 3)
  have bd : b.natDegree = 1 := by simpa [b] using natDegree_X_sub_C (1:ZMod 3)
  let p := b*b*h
  have pm : p.Monic := (bm.mul bm).mul hm
  have pd : p.natDegree = 2*L := by
    rw [show p = b*b*h by rfl,(bm.mul bm).natDegree_mul hm,bm.natDegree_mul bm,hd,bd]
    omega
  have pr : p.reverse = p := by
    unfold p
    rw [reverse_mul (by rw [(bm.mul bm).leadingCoeff,hm.leadingCoeff]; simp),
      reverse_mul (by rw [bm.leadingCoeff]; simp),hr,show b.reverse = -b from rev_linear,neg_mul_neg]
  let a := fun j => p.coeff (j+1)
  refine ⟨a,z,ho,?_,?_⟩
  · rw [← fold_mode hL pm pd pr (a := a) (fun _ _ => rfl)]
    simp [p,b]
  · rw [← fold_mode hL pm pd pr (a := a) (fun _ _ => rfl)]
    simp [p,hz]
end QutritETH
end

/- FindWords.lean -/
section
open Finset
namespace QutritETH
variable {X : Type} [Primcodable X]

theorem pr_rec_test {L i : X → ℕ} {w : X → Word3} {t : X → ℕ → ZMod 3}
    (hL : Primrec L) (hi : Primrec i) (hw : Primrec w) (ht : Primrec₂ t) :
    Primrec fun x => recurrence (L x) (letters (w x)) (t x) (i x) := by
  let s (x : X) (j : ℕ) := letters (w x) j *
    (t x (i x+(j+1)) + t x (i x+(2*L x-1-j)))
  have h2 := Primrec.nat_mul.comp (Primrec.const 2) hL
  have hm := Primrec.nat_sub.comp hL (Primrec.const 1)
  have j : Primrec (fun p : X × ℕ => p.2) := Primrec.snd
  have h : Primrec (fun p : X × ℕ => s p.1 p.2) :=
    pr_times.comp (pr_letters.comp (hw.comp Primrec.fst) j)
      (pr_plus.comp
        (ht.comp Primrec.fst (Primrec.nat_add.comp (hi.comp Primrec.fst)
          (Primrec.nat_add.comp j (Primrec.const 1))))
        (ht.comp Primrec.fst (Primrec.nat_add.comp (hi.comp Primrec.fst)
          (Primrec.nat_sub.comp ((Primrec.nat_sub.comp h2 (Primrec.const 1)).comp Primrec.fst) j))))
  exact pr_plus.comp (pr_plus.comp (pr_plus.comp (ht.comp Primrec.id hi)
    (ht.comp Primrec.id (Primrec.nat_add.comp hi h2))) (pr_sum pr_plus (f := s) hm h))
    (pr_times.comp (pr_letters.comp hw hm) (ht.comp Primrec.id (Primrec.nat_add.comp hi hL)))

theorem pr_test {L : X → ℕ} {w t : X → Word3}
    (hl : Primrec L) (hw : Primrec w) (ht : Primrec t) :
    PrimrecPred fun x => periodicTest (L x) (letters (w x)) (repeat3 (spanN (L x)) (t x)) := by
  have hn := pr_span.comp hl
  unfold periodicTest
  refine (Primrec.eq.comp (pr_cycle hn ht (Primrec.const 0)) (Primrec.const 1)).and ?_
  refine (Primrec.eq.comp (pr_rec_test (t := fun _ _ => 1) hl (Primrec.const 0) hw
    (Primrec₂.mk (Primrec.const 1))) (Primrec.const 0)).and ?_
  apply PrimrecPred.and
  · apply pr_all hn
    apply Primrec.eq.comp _ (Primrec.const 0)
    apply pr_rec_test (hl.comp Primrec.fst) Primrec.snd (hw.comp Primrec.fst)
    exact Primrec₂.mk (pr_cycle (hn.comp (Primrec.fst.comp Primrec.fst))
      (ht.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  · apply pr_all hn
    apply pr_all (hn.comp Primrec.fst)
    refine (Primrec.eq.comp Primrec.snd (Primrec.const 0)).or ?_
    apply Primrec.eq.comp _ (Primrec.const 0)
    apply pr_sum pr_plus (hn.comp (Primrec.fst.comp Primrec.fst))
    have proj : Primrec (fun p : ((X × ℕ) × ℕ) × ℕ => p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    exact pr_cycle (hn.comp proj) (ht.comp proj)
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem pr_decode : Primrec decodeWords :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const ([],[]))

theorem pr_search : PrimrecPred (fun p : ℕ × ℕ => candidate p.1 (decodeWords p.2)) := by
  have d := pr_decode.comp (Primrec.snd (α := ℕ) (β := ℕ))
  exact (Primrec.nat_lt.comp Primrec.fst (Primrec.const 2)).or
    (pr_test Primrec.fst (Primrec.fst.comp d) (Primrec.snd.comp d))

theorem search_words (h : ∀ L, ∃ w, candidate L w) :
    ∃ w : ℕ → Witness, Computable w ∧ ∀ L, candidate L (w L) := by
  classical
  let P := fun L n => candidate L (decodeWords n)
  have hx (L) : ∃ n, P L n := by
    obtain ⟨w,hw⟩ := h L
    exact ⟨Encodable.encode w,by unfold P decodeWords; rw [Encodable.encodek]; exact hw⟩
  have c := Computable.find (P := P) pr_search.computablePred hx
  exact ⟨_,pr_decode.to_comp.comp c,fun L => Nat.find_spec (hx L)⟩

end QutritETH
end

/- ExistWords.lean -/
section
open Finset
namespace QutritETH
def asFin3 (v : ZMod 3) : Fin 3 := v

def toWord (n : ℕ) (t : Coefs) : Word3 := (List.range n).map (fun j => asFin3 (t j))

theorem word_read {i n : ℕ} (t : Coefs) (hi : i < n) :
    letters (toWord n t) i = t i := by
  change (toWord n t).getD i 0 = asFin3 (t i)
  unfold toWord List.getD
  rw [List.getElem?_eq_getElem (by simp [hi])]
  simp

theorem word_mode {K : Type} [Field K] [Algebra (ZMod 3) K]
    {L : ℕ} (hL : 2 ≤ L) (a : Coefs) (z : K) :
    mode L (letters (toWord L a)) z = mode L a z := by
  rw [mode,mode,word_read _ (by omega : L-1 < L)]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [word_read _ (by omega : i < L)]

theorem candidate_exists (L : ℕ) : ∃ w, candidate L w := by
  by_cases hL : L < 2
  · exact ⟨([],[]),Or.inl hL⟩
  have hl : 2 ≤ L := by omega
  obtain ⟨a,z,ho,hu,hz⟩ := exists_modes hl
  obtain ⟨l,he⟩ := extractor (ExtK L)
  let t (i : ℕ) := l (z^i)
  let N := spanN L
  have e : repeat3 N (toWord N t) = t := by
    funext i
    rw [repeat3,word_read t (Nat.mod_lt _ (span_pos L))]
    unfold t
    have hp := pow_mod_orderOf z i
    rw [ho] at hp
    rw [hp]
  refine ⟨(toWord L a,toWord N t),Or.inr ?_⟩
  change periodicTest L (letters (toWord L a)) (repeat3 N (toWord N t))
  rw [e]
  refine ⟨by simpa [t] using he,?_,?_,?_⟩
  · rw [← mode_at_one,word_mode hl,hu]
  · intro i _
    have hm := (word_mode hl a z).trans hz
    simpa only [mul_one] using recurrence_mode _ _ z hm l 1 i
  · intro i _ k hk
    by_cases h : k = 0
    · exact Or.inl h
    · exact Or.inr (samples_cancel z ho l i k (by omega) hk)

theorem computed_coefficients :
    ∃ a : ℕ → Coefs, RecipeOK a ∧ ∀ L, ∃ w : Word3, a L = letters w ∧ ∃ s, candidate L (w,s) := by
  obtain ⟨w,hw,ht⟩ := search_words candidate_exists
  exact ⟨fun L => letters (w L).1,recipe_of_word _ (Computable.fst.comp hw),
    fun L => ⟨(w L).1,rfl,(w L).2,ht L⟩⟩
end QutritETH
end

/- NormalWord.lean -/
section
open PhysicsCommons.FloquetETH
namespace QutritETH

variable {L : ℕ}

theorem synth_bijective (hL : 2 ≤ L) (a : Coefs) (hu : mode L a (1:ZMod 3) = 0)
    (z : ExtK L) (ho : orderOf z = spanN L) (hz : mode L a z = 0)
    (l : ExtK L →ₗ[ZMod 3] ZMod 3) (hl : l 1 = 1) :
    Function.Bijective (synth L a z l) := by
  let : Fintype (ExtK L) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro v w he
    have hw : synth L a z l (v-w) = 0 := by rw [map_sub,he,sub_self]
    apply sub_eq_zero.mp
    apply obs_signal hL z ho l hl _ (2*L-1)
    exact frame_zero_obs a _ hL (signal_rec hL a hu z hz l (v-w)) hw
  · have h : Fintype.card (ExtK L) = 3^(2*(L-1)) := by
      rw [←Nat.card_eq_fintype_card,GaloisField.card 3 _ (by omega)]
    rw [Fintype.card_prod,h,Fintype.card_fun,chain_card,Fintype.card_prod,ZMod.card,
      show 3*3 = (3:ℕ)^2 by norm_num,←pow_add,←pow_mul,show 2+2*(L-1)=2*L by omega]

theorem certify_wall (hL : 2 ≤ L) (a : Coefs) (hu : mode L a (1:ZMod 3) = 0)
    (z : ExtK L) (ho : orderOf z = spanN L) (hz : mode L a z = 0) : Certified L a := by
  obtain ⟨l,hl⟩ := extractor (ExtK L)
  let e := AddEquiv.ofBijective (synth L a z l) (synth_bijective hL a hu z ho hz l hl)
  refine ⟨z,ho,⟨⟨e.symm,?_⟩⟩⟩
  intro v
  change e.symm (wallAct a v) = evolve z (e.symm v)
  apply e.injective
  rw [e.apply_symm_apply]
  have hh : wallAct a (e (e.symm v)) = e (evolve z (e.symm v)) :=
    synth_step L a hL hu z hz l (e.symm v)
  rwa [e.apply_symm_apply] at hh

theorem all_lengths :
    ∃ a : ℕ → Coefs, RecipeOK a ∧ ∀ L, 2 ≤ L → Certified L (a L) := by
  obtain ⟨a,hc,ha⟩ := computed_coefficients
  refine ⟨a,hc,?_⟩
  intro L hL
  obtain ⟨w,hw,s,hs⟩ := ha L
  obtain ⟨z,ho,hu,hz⟩ := good_word hL (w,s) hs
  rw [hw]
  exact certify_wall hL _ hu z ho hz
end QutritETH
end

/- Final.lean -/
section
open PhysicsCommons.FloquetETH in
theorem exists_localFloquet_strongETH_nonclock :
    ∃ (d q m : ℕ) (family : LocalCircuitFamily d q) (charge : Fin q → ZMod m) (z : ZMod m),
      0 < d ∧ 2 ≤ q ∧ 2 ≤ m ∧ (∃ a b, charge a ≠ charge b) ∧
        HasNonclockStrongETH family charge z := by
  obtain ⟨a,hc,hn⟩ := QutritETH.all_lengths
  exact QutritETH.wall_criterion a hc hn
end
