import IGBlueprint.Lib.N78_MweLns
import IGBlueprint.Lib.N78_1FinSlw
import IGBlueprint.Lib.N78_MufTxt
import IGBlueprint.Lib.N29_8PropDet

/-!
# Node 78.1: the lens `m` of a path, read from Borel data

`Fw A w`: `w` codes the normalised lift of `A`, which lies below its translate by one turn. `Pick`: the data `d` belong to the lens `m`.
**`gate_iff`**: the index `m` occurs and the gate is `q`, if and only if there are such data with the value `q` at the corner.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mwe
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.SeedM hiding walls_of_data lens_of_data data_of_lens lens_eq
open IGBlueprint.Lib.N78_Muf (lensGate)

abbrev Wl := C(ℝ, ℂ) × RawCurve × ℝ

/-- The code of the normalised lift, below its translate. -/
def Fw (A : Curve) (w : Wl) : Prop := Lifted A w.1 w.2.1 ∧ Norm w.1 w.2.2 ∧ Below w.1 (dk1 w.1)

/-- Such a code exists. -/
def Fine (A : Curve) : Prop := ∃ w, Fw A w

theorem Fw.cor {A : Curve} {w : Wl} (h : Fw A w) : Cor w.1 (dk1 w.1) := ⟨h.1.proper, proper_deck h.1.proper 1, h.2.2⟩

theorem held_iso {A : Curve} {w : Wl} (h : Fw A w) : ∃ o : ℝ ≃o ℝ, (heldLift A).pos = w.1 ∘ o := by
  obtain ⟨L, r, τ⟩ := w
  obtain ⟨l1, hN, -⟩ := h
  dsimp only at l1 hN ⊢
  have hha := held_norm l1.lifts
  set a := heldLift A
  obtain ⟨n, o, ho⟩ := lift_unique l1.lifts hha.1
  change a.pos = deck n ∘ L ∘ o at ho
  have hn0 : n = 0 := by
    have hre (s : ℝ) : (a.pos s).re = (L (o s)).re := by rw [ho]; simp [deck]
    have hleast : IsLeast {s | 0 ≤ (a.pos s).re} (o.symm τ) := by
      refine ⟨?_, fun s hs => ?_⟩
      · change 0 ≤ (a.pos (o.symm τ)).re
        rw [hre, o.apply_symm_apply]
        exact hN.1
      · have h1 : τ ≤ o s := hN.least.2 (show o s ∈ {s | 0 ≤ (L s).re} by
          change 0 ≤ (L (o s)).re
          rw [← hre]; exact hs)
        simpa using o.symm.monotone h1
    have h2 : (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn := hha.2
    rw [hleast.csInf_eq] at h2
    have h3 : (a.pos (o.symm τ)).im = (L τ).im + n * fullTurn := by
      rw [ho]; simp [deck]; try ring
    rw [h3] at h2
    have hT : 0 < fullTurn := by unfold fullTurn; positivity
    obtain ⟨m, -, huniq⟩ := existsUnique_add_zsmul_mem_Ico hT (L τ).im 0
    have e1 := huniq n (by simpa using h2)
    have e2 := huniq 0 (by simpa using hN.2.2)
    rw [e1, e2]
  rw [hn0, deck_zero_comp] at ho
  exact ⟨o, ho⟩

theorem inc_iff {A : Curve} {w : Wl} (h : Fw A w) (l : Lens) :
    l.incident (heldLift A) ((heldLift A).translate 1) ↔ l.incident (pas w.1) (pas (dk1 w.1)) := by
  obtain ⟨o, ho⟩ := held_iso h
  refine incident_congr (a' := pas w.1) (c' := pas (dk1 w.1)) h.cor.lf h.cor.lg o o ho ?_ l
  show deck 1 ∘ (heldLift A).pos = (deck 1 ∘ w.1) ∘ o
  rw [ho]; rfl

/-! ### The lens of the data -/

variable {f g : ℝ → ℂ} {l : Lens} {z : ℂ} {d : Dt}

theorem lift_ok (hc : Cor f g) (hl : l.incident (pas f) (pas g)) : N29_7Fin.LiftOK l :=
  (N29_7Fin.exists_walls (a := pas f) (c := pas g) hc.lf hc.lg hl.1 hl.2.2).1

/-- The lens in the chart where the point has height one. -/
theorem raise (hc : Cor f g) (hl : l.incident (pas f) (pas g)) (hz : z ∈ points l.dom) :
    ∃ l' : Lens, l'.incident (pas f) (pas g) ∧ l'.dom = l.dom ∧ l'.entry = l.entry ∧ ∃ u ∈ H, u.im = 1 ∧ l'.liftMap u = z := by
  obtain ⟨u, hu, e⟩ := (lift_ok hc hl).surj hz
  have hr : 0 < u.im := hu
  have hv : (u.im : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨N29_7Fin.dil l u.im, N29_7Fin.incident_dil hr hl, rfl, ?_, ((u.im⁻¹ : ℝ) : ℂ) * u, ?_, ?_, ?_⟩
  · show (N29_7Fin.dil l u.im).chart (pt 0) = l.chart (pt 0)
    rw [N29_7Fin.dil_pt, mul_zero]
  · show 0 < (((u.im⁻¹ : ℝ) : ℂ) * u).im
    rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 hr) hr
  · rw [Complex.im_ofReal_mul]; exact inv_mul_cancel₀ hr.ne'
  · rw [N29_7Fin.liftMap_dil, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hv, one_mul, e]

theorem data_ex (hc : Cor f g) (hl : l.incident (pas f) (pas g)) (hz : z ∈ points l.dom) : ∃ d : Dt, Data f g z d := by
  obtain ⟨l', h1, h2, -, u, hu, h3, h4⟩ := raise hc hl hz
  exact data_of_lens hc h1 hu h3 h4 (h2 ▸ hz)

theorem data_same (hc : Cor f g) (hl : l.incident (pas f) (pas g)) (hz : z ∈ points l.dom) (hd : Data f g z d) :
    points l.dom = range d.F ∧ l.entry = d.c (kr 0) := by
  obtain ⟨l₁, h1, h2, h3, u, hu, h4, h5⟩ := raise hc hl hz
  obtain ⟨l', hi', hlift, hz'⟩ := lens_of_data hc hd
  have hz1 : z ∈ points l₁.dom := h2 ▸ hz
  have heq := lens_eq hc h1 hi' hz1 hz' hu d.u.2 h4 hd.seed.1 h5 ((hlift d.u).trans hd.seed.2)
  have ok := lift_ok hc h1
  have ok' := lift_ok hc hi'
  have hlm : ∀ v : Hs, l₁.liftMap v = d.F v := fun v => by
    rw [← hlift v]
    show unpack (l₁.chart (pt v.1)) = unpack (l'.chart (pt v.1))
    rw [heq (subset_closure ⟨_, v.2, rfl⟩)]
  constructor
  · rw [← h2]
    ext y
    constructor
    · intro hy
      obtain ⟨v, hv, e⟩ := ok.surj hy
      exact ⟨⟨v, hv⟩, (hlm ⟨v, hv⟩).symm.trans e⟩
    · rintro ⟨v, rfl⟩
      rw [← hlm v]; exact ok.maps v.2
  · rw [← h3]
    have key : ∀ v : Hs, l₁.chart (kh v).1 = d.c (kh v) := fun v => by
      have h0 : v.1 ∈ closure H \ {0} := ⟨subset_closure v.2, fun h => by
        have h6 : (0 : ℝ) < v.1.im := v.2
        rw [show v.1 = 0 from h] at h6; simp at h6⟩
      rw [hd.chart v, ← hlm v]; exact ok.chart v.1 h0
    have hdense : Dense (range kh) := by
      rw [Subtype.dense_iff]
      intro q hq
      refine closure_mono ?_ hq
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨kh ⟨v, hv⟩, ⟨_, rfl⟩, rfl⟩
    have hct : Continuous fun z : Kh => l₁.chart z.1 := h1.1.2.2.1.domRestrict
    have h := Continuous.ext_on hdense hct d.c.continuous (by
      rintro _ ⟨v, rfl⟩
      exact key v)
    exact congrFun h (kr 0)

/-! ### The index -/

/-- The logarithms of a point of the list. -/
def lg (n : ℕ) (k : ℤ) : ℂ := Complex.log (planeList n) + k * (2 * π * Complex.I)

theorem phy_iff (l : Lens) (n : ℕ) : planeList n ∈ l.physical ↔ planeList n ≠ 0 ∧ ∃ k, lg n k ∈ points l.dom := by
  constructor
  · rintro ⟨y, hy, e⟩
    have h0 : planeList n ≠ 0 := e ▸ Complex.exp_ne_zero y
    refine ⟨h0, ?_⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e.trans (Complex.exp_log h0).symm)
    exact ⟨k, by unfold lg; rw [← hk]; exact hy⟩
  · rintro ⟨h0, k, hk⟩
    refine ⟨_, hk, ?_⟩
    unfold lg
    rw [Complex.exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩, Complex.exp_log h0]

/-- The data belong to the lens `m`. -/
def Pick (w : Wl) (d : Dt) (m : ℕ) (k : ℤ) : Prop :=
  planeList m ≠ 0 ∧ Data w.1 (dk1 w.1) (lg m k) d ∧ ∀ i < m, planeList i ≠ 0 → ∀ k', lg i k' ∉ range d.F

theorem gate_iff {A : Curve} {w : Wl} (h : Fw A w) {m : ℕ} {q : Sph} :
    (m ∈ lensIdx A ∧ lensGate A m = q) ↔ ∃ k d, Pick w d m k ∧ expPacked (d.c (kr 0)) = q := by
  have hc := h.cor
  have hinj : InjOn Complex.exp (Gap w.1 (deck 1 ∘ w.1)) := (bijOn_gap h.1.proper h.2.2).injOn
  constructor
  · rintro ⟨hm, rfl⟩
    obtain ⟨⟨hi, -⟩, h1, h2⟩ : stubLensAt A m (lensAt A m) := Classical.epsilon_spec hm
    have hi' := (inc_iff h _).1 hi
    obtain ⟨h0, k, hk⟩ := (phy_iff _ _).1 h1
    obtain ⟨d, hd⟩ := data_ex hc hi' hk
    obtain ⟨e1, e2⟩ := data_same hc hi' hk hd
    refine ⟨k, d, ⟨h0, hd, fun i him h3 k' h4 => h2 i him ((phy_iff _ _).2 ⟨h3, k', e1 ▸ h4⟩)⟩, ?_⟩
    unfold lensGate; rw [e2]
  · rintro ⟨k, d, ⟨h0, hd, h2⟩, rfl⟩
    obtain ⟨l, hi, -, hk⟩ := lens_of_data hc hd
    obtain ⟨e1, e2⟩ := data_same hc hi hk hd
    obtain ⟨r, hr, hs⟩ := N29_8Prop.exists_scale (lift_ok hc hi)
    have hst : stubLensAt A m (N29_7Fin.dil l r) :=
      ⟨⟨(inc_iff h _).2 (N29_7Fin.incident_dil hr hi), hs⟩, (phy_iff _ _).2 ⟨h0, k, hk⟩, fun i him h3 => by
        obtain ⟨h4, k', h5⟩ := (phy_iff _ _).1 h3
        exact h2 i him h4 k' (e1 ▸ (show lg i k' ∈ points l.dom from h5))⟩
    have hm : m ∈ lensIdx A := ⟨_, hst⟩
    refine ⟨hm, ?_⟩
    obtain ⟨⟨hi1, -⟩, h1, -⟩ : stubLensAt A m (lensAt A m) := Classical.epsilon_spec hm
    have hi1' := (inc_iff h _).1 hi1
    obtain ⟨-, k', hk'⟩ := (phy_iff _ _).1 h1
    have sub : ∀ {l : Lens}, l.incident (pas w.1) (pas (dk1 w.1)) → points l.dom ⊆ Gap w.1 (deck 1 ∘ w.1) := fun {l} hl => by
      obtain ⟨z0, -, hU⟩ := hl.2.1
      rw [hU]; exact connectedComponentIn_subset _ _
    have e3 : lg m k' = lg m k := hinj (sub hi1' hk') (sub hi hk) (by
      unfold lg
      rw [Complex.exp_eq_exp_iff_exists_int.2 ⟨k', rfl⟩, Complex.exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩])
    unfold lensGate
    rw [(data_same hc hi1' (e3 ▸ hk') hd).2]

/-! ### Both paths of a good pair -/

theorem fine_of_good {x : DirectedPair} (h : Good x) : Fine x.1 ∧ Fine x.2 := by
  obtain ⟨⟨⟨L, M⟩, ⟨r1, r2⟩, τ⟩, ⟨l1, l2, hN, hc⟩, -⟩ := wit_of_good h
  dsimp only at l1 l2 hN hc
  refine ⟨⟨(L, r1, τ), l1, hN, hc.lo.trans hc.hi⟩, ?_⟩
  have hMM : Below M (deck 1 ∘ M) := hc.hi.trans (SeedM.below_trans hc.lf hc.lg hc.lo 1)
  obtain ⟨h1, h2⟩ := held_norm l2.lifts
  obtain ⟨L', r', hL, l'⟩ := lifted_of_lifts h1
  obtain ⟨n, o, ho⟩ := lift_unique l2.lifts h1
  change (heldLift x.2).pos = deck n ∘ M ∘ o at ho
  rw [← hL] at h2 ho
  refine ⟨(L', r', _), l', norm_of l'.proper h2, ?_⟩
  have h3 := SeedM.below_trans hc.lg (proper_deck hc.lg 1) hMM n
  have e1 : range (deck n ∘ M) = range L' := by
    rw [ho]; exact (range_time (deck n ∘ M) o).symm
  refine below_congr e1 ?_ h3
  rw [coe_dk1, range_comp (deck 1) L', ← e1, ← range_comp, ← Function.comp_assoc, ← Function.comp_assoc]
  congr 1
  funext t
  simp only [Function.comp_apply, deck]; ring

end IGBlueprint.Lib.N78_Mwe
