import IGBlueprint.Lib.N11_4SdmSta

/-! # Node 11.4, the middle of a walk: the laws in the gates along the path

`Pick`: the outcome of `Setup.three`, with a state `I y` for each walk which only follows the flank. `muOf j t w`: the law of the field in the gate `j` in
the world `t` at the state `w` of the path. For `j = 1, 2`: before the next stroke, or after the last one. For `j = 0`: before, or after, the first
stroke. `Pick.tilt`: one stroke. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1Wid (tallC)
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row)

variable {A : Scheme}

section prb
variable [Tall]

/-- A law with a default. -/
def prb (μ : Measure (Row 1)) : Measure (Row 1) := if IsProbabilityMeasure μ then μ else Measure.dirac fun _ => 0

instance (μ : Measure (Row 1)) : IsProbabilityMeasure (prb μ) := by
  unfold prb
  split_ifs with h
  exacts [h, inferInstance]

theorem prb_eq {μ : Measure (Row 1)} (h : IsProbabilityMeasure μ) : prb μ = μ := ite_eq_left h

end prb

section defs
variable [Tall] (Φ : Strand A) (δ : ℝ) (C : Fin 3 → Pt → Comparison 1) (r : Rule Ref) (b : Back r) (V : Set (Env × Curve)) (S : Env × Curve → Pt)
  (I : Env → Pt) (γ : Fin 3 → (Env × Curve) × Curve → ℝ)

/-- The laws of the field after a good stroke. -/
def KC (j : Fin 3) (y : (Env × Curve) × Curve) : Bool → Measure HField :=
  if h : ∃ KK, Fk Φ.k δ (C j (S y.1)) y.2 (-γ j y) KK then h.choose else fun _ => 0

/-- The law in the gate before a stroke. -/
def bef (j : Fin 3) (t : Bool) (z : Pt) : Measure (Row 1) := ini₀ Φ.k δ (C j z) !t

/-- The law in the gate after a stroke. -/
def aft (j : Fin 3) (t : Bool) (y : (Env × Curve) × Curve) : Measure (Row 1) := ob Φ.k δ (C j (S y.1)) (!t) (KC Φ δ C S γ j y !t)

/-- The first stroke of a path with `n + 1` strokes. -/
def fst : ℕ → Env × Curve → (Env × Curve) × Curve
  | 0, w => lst r b see w
  | n + 1, w => fst n (lst r b see w).1

def raw (j : Fin 3) (t : Bool) (w : Env × Curve) : Measure (Row 1) :=
  if j = 0 then
    if Boxed Φ.i Φ.a Φ.u then if b.cnt (see w.1, w.2) = 0 then bef Φ δ C j t (S w) else aft Φ δ C S γ j t (fst r b (b.cnt (see w.1, w.2) - 1) w)
    else 0
  else if w ∈ V then bef Φ δ C j t (S w) else if b.cnt (see w.1, w.2) = 0 then bef Φ δ C j t (I w.1) else aft Φ δ C S γ j t (lst r b see w)

/-- **The law in the gate `j`, in the world `t`, at the state `w`.** -/
def muOf (j : Fin 3) (t : Bool) (w : Env × Curve) : Measure (Row 1) := prb (raw Φ δ C r b V S I γ j t w)

end defs

/-- The outcome of `Setup.three`. -/
structure Pick [Tall] (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ) (C : Fin 3 → Pt → Comparison 1) (T : Fin 4 → Pt → Measure Curve)
    (Rf : Kernel (Ref × Curve) Curve) (r : Rule Ref) (b : Back r) (St : Kernel (Env × Curve) Curve) (E : Set Env)
    (V : Set (Env × Curve)) (Gs : Set ((Env × Curve) × Curve)) (S : Env × Curve → Pt) (n : ℕ) (F : Set (Ref × Curve))
    (I : Env → Pt) (γ : Fin 3 → (Env × Curve) × Curve → ℝ) (G : Set ((Env × Curve) × Curve)) : Prop where
  set : Setup Φ N₀ B₀ N B δ H C T Rf r b St E V Gs S n F
  sub : G ⊆ Gs
  good : ∀ y ∈ G, ∀ j, y.1 ∈ Setup.used Φ r j → ∃ KK, Fk Φ.k δ (C j (S y.1)) y.2 (-γ j y) KK
  zero : ∀ j y, y.1 ∉ Setup.used Φ r j → γ j y = 0
  idle : ∀ y ∈ E, (see y, r.ini (see y)) ∈ F → Ready Φ N₀ B₀ (I y) ∧ (I y).μ = .idle ∧ (I y).env Φ = y ∧ (I y).m = r.ini (see y) ∧
    Over Φ (I y).y y.2 (I y).m

namespace Pick
variable [Tall] {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {C : Fin 3 → Pt → Comparison 1} {T : Fin 4 → Pt → Measure Curve}
  {Rf : Kernel (Ref × Curve) Curve} {r : Rule Ref} {b : Back r} {St : Kernel (Env × Curve) Curve} {E : Set Env}
  {V : Set (Env × Curve)} {Gs : Set ((Env × Curve) × Curve)} {S : Env × Curve → Pt} {n : ℕ} {F : Set (Ref × Curve)}
  {I : Env → Pt} {γ : Fin 3 → (Env × Curve) × Curve → ℝ} {G : Set ((Env × Curve) × Curve)}
  (h : Pick Φ N₀ B₀ N B δ H C T Rf r b St E V Gs S n F I γ G)
include h

theorem rdy {w : Env × Curve} (hw : w ∈ V) : Ready Φ N₀ B₀ (S w) := (h.set.chn.ready w hw).2.2.1

theorem stk {y : (Env × Curve) × Curve} (hy : y ∈ G) : y.1 ∈ V ∧ Stroke Φ (S y.1) y.2 := h.set.chn.arcs y (h.sub hy)

theorem reads : Reads r b see V G := fun y m σ hs hv _ => h.set.chn.back (y, m) hv σ (h.stk hs).2

theorem kc {y : (Env × Curve) × Curve} (hy : y ∈ G) {j : Fin 3} (hj : y.1 ∈ Setup.used Φ r j) :
    Fk Φ.k δ (C j (S y.1)) y.2 (-γ j y) (KC Φ δ C S γ j y) := by
  have hx := h.good y hy j hj
  unfold KC
  rw [dite_eq_left hx]
  exact hx.choose_spec

/-- The laws before and after a good stroke. -/
theorem rk_bef {z : Pt} (hz : Ready Φ N₀ B₀ z) {j : Fin 3} (hj : Act j z) (t : Bool) :
    ∃ K, bef Φ δ C j t z = ob Φ.k δ (C j z) (!t) K ∧ Rk Φ.k δ (C j z) (Curve.const z.d.launch) (!t) K :=
  ⟨_, rfl, rk_ini h.set.hH h.set.hδ h.set.cap h.set.hk hz hj _⟩

theorem rk_aft {y : (Env × Curve) × Curve} (hy : y ∈ G) {j : Fin 3} (hj : y.1 ∈ Setup.used Φ r j) (t : Bool) :
    ∃ K, aft Φ δ C S γ j t y = ob Φ.k δ (C j (S y.1)) (!t) K ∧ Rk Φ.k δ (C j (S y.1)) y.2 (!t) K :=
  ⟨_, rfl, (h.kc hy hj).rk h.set.hδ (h.set.cap.valid _ (h.rdy (h.stk hy).1) j ((h.set.act_iff (h.stk hy).1 j).2 hj)) _⟩

theorem prob_bef {z : Pt} (hz : Ready Φ N₀ B₀ z) {j : Fin 3} (hj : Act j z) (t : Bool) : IsProbabilityMeasure (bef Φ δ C j t z) := by
  obtain ⟨K, e, hK⟩ := h.rk_bef hz hj t
  rw [e]
  exact hK.prob h.set.hH h.set.hδ (h.set.cap.valid z hz j hj)

theorem prob_aft {y : (Env × Curve) × Curve} (hy : y ∈ G) {j : Fin 3} (hj : y.1 ∈ Setup.used Φ r j) (t : Bool) : IsProbabilityMeasure (aft Φ δ C S γ j t y) := by
  obtain ⟨K, e, hK⟩ := h.rk_aft hy hj t
  rw [e]
  exact hK.prob h.set.hH h.set.hδ (h.set.cap.valid _ (h.rdy (h.stk hy).1) j ((h.set.act_iff (h.stk hy).1 j).2 hj))

theorem tilt_one {y : (Env × Curve) × Curve} (hy : y ∈ G) {j : Fin 3} (hj : y.1 ∈ Setup.used Φ r j) :
    Tilt (bef Φ δ C j false (S y.1)) (bef Φ δ C j true (S y.1)) (aft Φ δ C S γ j false y) (aft Φ δ C S γ j true y) (γ j y) :=
  (h.kc hy hj).tilt (@Setup.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.set) h.set.hH h.set.hδ h.set.hk h.set.hB
    (h.set.cap.valid _ (h.rdy (h.stk hy).1) j ((h.set.act_iff (h.stk hy).1 j).2 hj))

/-- Two states of one walk have the same key. -/
theorem key_eq {w w' : Env × Curve} (hw : w ∈ V) (hw' : w' ∈ V) (e : w.1 = w'.1) : key Φ (S w) = key Φ (S w') := by
  obtain ⟨e1, e2⟩ := h.set.chn.same w hw w' hw' e
  have u1 : (S w).u = w.1.2 := congrArg Prod.snd (h.set.chn.ready w hw).2.2.2.2.1
  have u2 : (S w').u = w'.1.2 := congrArg Prod.snd (h.set.chn.ready w' hw').2.2.2.2.1
  unfold key
  rw [e1, e2, u1, u2, e]

/-- **The way along the flank does not change the law**: after a stroke it is the law before the next one. -/
theorem carry {y : (Env × Curve) × Curve} (hy : y ∈ G) {w : Env × Curve} (hw : w ∈ V) (e1 : w.1 = y.1.1) (e2 : w.2 = r.nx ((see y.1.1, y.1.2), y.2))
    {j : Fin 3} (hj : j ≠ 0) (t : Bool) : aft Φ δ C S γ j t y = bef Φ δ C j t (S w) := by
  obtain ⟨hv, hs⟩ := h.stk hy
  have hu : y.1 ∈ Setup.used Φ r j := fun h => absurd h hj
  have ha : ∀ z, Act j z := fun z h => absurd h hj
  have p1 := h.prob_aft hy hu t
  have p2 := h.prob_bef (h.rdy hw) (ha _) t
  obtain ⟨K, e, hK⟩ := h.rk_aft hy hu t
  obtain ⟨K', e', hK'⟩ := h.rk_bef (h.rdy hw) (ha (S w)) t
  refine eq_of_af fun ε hε => ?_
  obtain ⟨R₀, hR₀, hn⟩ := obs_near h.set.hH h.set.hδ (@Setup.near _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.set) h.set.hk h.set.hB N hε
  -- a radius which contains all gates
  obtain ⟨R, c1, c2, c3⟩ : ∃ R : ℝ, R₀ ≤ R ∧ 2 * H < R ∧ |Φ.h Φ.a + Φ.h Φ.b| + 2 * H < R :=
    ⟨max R₀ (max (2 * H) (|Φ.h Φ.a + Φ.h Φ.b| + 2 * H) + 1), le_max_left _ _, lt_max_of_lt_right (lt_add_of_le_of_pos (le_max_left _ _) one_pos),
      lt_max_of_lt_right (lt_add_of_le_of_pos (le_max_right _ _) one_pos)⟩
  have hR : 0 < R := hR₀.trans_le c1
  rw [e, e']
  obtain ⟨-, -, -, m1, env1, pm1⟩ := h.set.chn.ready y.1 hv
  obtain ⟨-, -, -, m2, env2, pm2⟩ := h.set.chn.ready w hw
  obtain ⟨ex, ey⟩ := h.set.chn.same y.1 hv w hw e1.symm
  have eu : (S y.1).u = (S w).u := (congrArg Prod.snd env1).trans ((congrArg Prod.snd e1.symm).trans (congrArg Prod.snd env2).symm)
  have fl := h.set.chn.follow y.1 hv y.2 hs
  have bk := h.set.chn.back y.1 hv y.2 hs
  -- the next stroke starts at a mark
  have ml : (S w).μ = .launch := by
    cases hm : (S w).μ with
    | launch => rfl
    | idle => exact absurd hm m2
    | fresh =>
      exfalso
      have h1 := ((h.set.chn.ini w.1 w.2 hw).1.1 hm).2
      have h2 := bk.2
      rw [← e2, h1, e1, b.zero] at h2
      omega
  refine close_rk h.set.cap hR ⟨c2, Or.inr c3⟩ (hn R c1) (h.rdy hv) (h.rdy hw) (h.key_eq hv hw e1.symm) (ha _) (ha _) (Or.inl hs) (Or.inr rfl)
    (h.set.chn.firm _ hv _ hs) (firm_const _) (fun g s1 s2 => ?_) hK hK'
  exact h.set.car _ _ _ (h.rdy hv) (h.rdy hw) m1 ml ex ey eu hs (by rw [pm2, e2]; exact fl) j hj g s1 s2 R hR

end Pick

end IGBlueprint.Lib.N11_4Sdm
