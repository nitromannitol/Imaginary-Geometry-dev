import IGBlueprint.Lib.N78_MylInA
import IGBlueprint.Lib.N34_3_SepTools

/-! Two second chords of one first chord which have the same part after their access to the filled
stub bound the same lenses at every point outside the filled stub. Deterministic. -/

/-! Taken over from the other group: `proposals/open-pieces/78.1/joined/J78/Same.lean` (group-a/open-pieces), text and names unchanged. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open InteractingSLE.WangWu (jordanIn)

namespace W78.Same

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin W78.Inside

local notation "I" => unitInterval

/-! ### Lenses of two proper lines -/

/-- `N29_5Fin.cell_of_incident` for any two ordered proper lines. -/
theorem cell_of {a c : Passage} (ha : ProperLine a.pos) (hC : ProperLine c.pos)
    (hac : Below a.pos c.pos) {l : Lens} (hl : l.incident a c) :
    ∃ s₀ s₁ t₀ t₁, Cell a.pos c.pos s₀ s₁ t₀ t₁ ∧ l.entry = pt (lineArc a.pos s₀) ∧
      l.exit = pt (lineArc a.pos s₁) ∧ l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
  obtain ⟨hv, ⟨z, hz, hU⟩, hw1, hw2, -, -⟩ := hl
  obtain ⟨s₀, s₁, t₀, t₁, h, hin, -⟩ := exists_cell ha hC hac (show z ∈ Gap a.pos c.pos from hz)
  have hU' : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) :=
    hU.trans (h.comp_eq ha hC hac hin)
  have hroom : l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
    show packed '' points l.dom = _
    have : (packed : ℂ → Sph) = pt ∘ pk := rfl
    rw [this, image_comp, hU', image_preimage_eq_iff.2 (range_pk ▸ h.inside_Diam)]
  have hcl : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
  have key : ∀ {p : Sph}, p ∈ closure l.room → p ∈ a.packedLine.trace → p ∈ c.packedLine.trace →
      ∃ s, (s = s₀ ∨ s = s₁) ∧ p = pt (lineArc a.pos s) := by
    intro p hp hpa hpc
    obtain ⟨s, hs, rfl⟩ := packed_point ha hpa
    obtain ⟨t, ht, he⟩ := packed_point hC hpc
    have he : lineArc a.pos s = lineArc c.pos t := OnePoint.coe_injective he
    rw [hcl] at hp
    obtain ⟨w, hw, hwe⟩ := hp
    have hwe : w = lineArc a.pos s := OnePoint.coe_injective hwe
    rw [hwe] at hw
    have hsI := h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl hs hw
    refine ⟨s, ?_, rfl⟩
    rcases hsI.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    rcases hsI.2.eq_or_lt with h2 | h2
    · exact Or.inr h2
    · exact absurd he (h.free s ⟨h1, h2⟩ t ht)
  have h0 : pt 0 ∈ closure half := IGBlueprint.Lib.N4_5.pt_mem_closure_half (by simp)
  have hbij := hv.2.2.2.1
  obtain ⟨s, hs, hen⟩ := key (hbij.mapsTo h0) hw1.1 hw2.1
  obtain ⟨s', hs', hex⟩ := key (hbij.mapsTo IGBlueprint.Lib.N4_5.pole_mem_closure_half) hw1.2.1 hw2.2.1
  have hne : s ≠ s' := by
    rintro rfl
    exact OnePoint.coe_ne_infty (0 : ℂ)
      (hbij.injOn h0 IGBlueprint.Lib.N4_5.pole_mem_closure_half (hen.trans hex.symm))
  have hsm : ∀ {r : ℝ}, (r = s₀ ∨ r = s₁) → r ∈ Icc (0 : ℝ) 1 := by
    rintro r (rfl | rfl)
    · exact h.s0I
    · exact h.s1I
  have hen' : l.entry = pt (lineArc a.pos s) := hen
  have hex' : l.exit = pt (lineArc a.pos s') := hex
  have hle : s ≤ s' := by
    rw [hen', hex'] at hw1
    exact (precedes_iff ha (hsm hs) (hsm hs')).1 hw1
  have hslt := h.slt
  refine ⟨s₀, s₁, t₀, t₁, h, ?_, ?_, hroom⟩
  · rcases hs with rfl | rfl
    · exact hen'
    · rcases hs' with rfl | rfl
      · exact absurd hle (not_le.2 hslt)
      · exact absurd rfl hne
  · rcases hs' with rfl | rfl
    · rcases hs with rfl | rfl
      · exact absurd rfl hne
      · exact absurd hle (not_le.2 hslt)
    · exact hex'

/-- A point of a wall of a cell is in the closure of the lens. -/
theorem wall_closure {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    {s₀ s₁ t₀ t₁ : ℝ} (h : Cell f g s₀ s₁ t₀ t₁) {l : Lens}
    (hr : l.room = pt '' jordanIn (loop f g s₀ s₁ t₀ t₁)) {e : ℝ → ℂ} {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (hm : lineArc e v ∈ loop f g s₀ s₁ t₀ t₁) :
    e (lt v) ∈ closure (points l.dom) := by
  have hcl := InteractingSLE.WangWu.closure_jordanIn (h.jordan hf hg)
  have h1 : pt (lineArc e v) ∈ closure l.room := by
    rw [hr, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan hf hg)), hcl]
    exact ⟨_, Or.inr hm, rfl⟩
  have e1 : lineArc e v = pk (e (lt v)) := by
    unfold lineArc
    rw [if_neg (not_le.2 hv.1), if_neg (not_le.2 hv.2)]
  rw [e1, ← packed_eq] at h1
  exact IGBlueprint.Lib.N34_3.mem_closure_of_packed h1

/-- Two proper lines which run together on an interval share a piece, in both orders. -/
theorem shared_of {f g : Passage} (hf : ProperLine f.pos) (hg : ProperLine g.pos)
    (fI : f.I = univ) (gI : g.I = univ) {σ₁ σ₂ : ℝ} (h12 : σ₁ < σ₂)
    (h : ∀ σ ∈ Icc σ₁ σ₂, g.pos σ ∈ range f.pos) : g.sharedAny f ∧ f.sharedAny g := by
  obtain ⟨τ, hinj, hp⟩ := shared_pieces (f := f) (g := g) hf hg h12 h
  have m1 : σ₁ ∈ Icc σ₁ σ₂ := left_mem_Icc.2 h12.le
  have m2 : σ₂ ∈ Icc σ₁ σ₂ := right_mem_Icc.2 h12.le
  have hne : τ σ₁ ≠ τ σ₂ := fun e => h12.ne (hinj m1 m2 e)
  constructor
  · exact ⟨σ₁, by simp [gI], σ₂, by simp [gI], τ σ₁, by simp [fI], τ σ₂, by simp [fI], h12, hne,
      hp σ₁ m1 σ₂ m2 h12.ne⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨τ σ₁, by simp [fI], τ σ₂, by simp [fI], σ₁, by simp [gI], σ₂,
        by simp [gI], hlt, h12.ne, (hp σ₁ m1 σ₂ m2 h12.ne).symm⟩
    · exact ⟨τ σ₂, by simp [fI], τ σ₁, by simp [fI], σ₂, by simp [gI], σ₁,
        by simp [gI], hlt, h12.ne', (hp σ₂ m2 σ₁ m1 h12.ne').symm⟩

/-- An interval of the parameter of the line inside an interval of the parameter of the packed line. -/
theorem lt_interval {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h01 : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ σ₁ σ₂, σ₁ < σ₂ ∧ ∀ σ ∈ Icc σ₁ σ₂, ∃ v ∈ Ioo r₀ r₁, v ∈ Ioo (0 : ℝ) 1 ∧ lt v = σ := by
  have hm1 : r₀ + (r₁ - r₀) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm2 : r₀ + 2 * (r₁ - r₀) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨_, _, lt_strictMono hm1 hm2 (by linarith), fun σ hσ => ?_⟩
  obtain ⟨v, hv, hvσ⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt σ
  have hu1 : r₀ + (r₁ - r₀) / 3 ≤ v := (lt_strictMono.le_iff_le hm1 hv).1 (hvσ.symm ▸ hσ.1)
  have hu2 : v ≤ r₀ + 2 * (r₁ - r₀) / 3 := (lt_strictMono.le_iff_le hv hm2).1 (hvσ.symm ▸ hσ.2)
  exact ⟨v, ⟨by linarith, by linarith⟩, hv, hvσ⟩

theorem lt_cont : ContinuousOn lt (Ioo 0 1) := by
  unfold IGBlueprint.Lib.N29_5Fin.lt
  refine ContinuousOn.log ?_ fun t ht => (lt_pos ht).ne'
  exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht => (sub_pos.2 ht.2).ne'

/-! ### Clocks -/

/-- A drawn line does not stand still. -/
theorem draw_still {b : Passage} (hb : ProperLine b.pos) {v₁ v₂ : ℝ} (h0 : 0 ≤ v₁) (h12 : v₁ < v₂)
    (h1 : v₂ ≤ 1) {p : Sph} (h : ∀ v ∈ Icc v₁ v₂, draw b v = p) : False := by
  obtain ⟨σ₁, σ₂, hσ, hin⟩ := lt_interval h0 h12 h1
  have hmem : ∀ σ ∈ Icc σ₁ σ₂, pt (Complex.exp (b.pos σ)) = p := by
    intro σ hs
    obtain ⟨v, hv, hv01, hvσ⟩ := hin σ hs
    rw [← hvσ, ← draw_mid b hv01]
    exact h v (Ioo_subset_Icc_self hv)
  have m1 : σ₁ ∈ Icc σ₁ σ₂ := left_mem_Icc.2 hσ.le
  have m2 : σ₂ ∈ Icc σ₁ σ₂ := right_mem_Icc.2 hσ.le
  set w := Complex.exp (b.pos σ₁) with hw
  have hcount : {z : ℂ | Complex.exp z = w}.Countable := by
    refine (countable_range fun n : ℤ => b.pos σ₁ + n * (2 * (Real.pi : ℂ) * Complex.I)).mono ?_
    intro z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hz
    exact ⟨n, hn.symm⟩
  have hsub : b.pos '' Icc σ₁ σ₂ ⊆ {z : ℂ | Complex.exp z = w} := by
    rintro _ ⟨σ, hs, rfl⟩
    exact OnePoint.coe_injective ((hmem σ hs).trans (hmem σ₁ m1).symm)
  have := (hcount.mono hsub).isTotallyDisconnected _ subset_rfl
    (isPreconnected_Icc.image _ hb.cont.continuousOn)
  exact hσ.ne (hb.inj (this (mem_image_of_mem _ m1) (mem_image_of_mem _ m2)))

/-- The clock of a drawn line is a homeomorphism of the unit interval. -/
theorem draw_clock {b : Passage} (hb : ProperLine b.pos) {B : Curve} (hB : B = Curve.ofFun (draw b)) :
    ∃ ψ : I → I, Continuous ψ ∧ StrictMono ψ ∧ Surjective ψ ∧ ∀ u : I, B.run (ψ u) = draw b u := by
  have hne : draw b 1 ≠ draw b 0 := by
    rw [draw_one, draw_zero]; exact OnePoint.infty_ne_coe 0
  obtain ⟨ψ, hc, hm, -, hs, hrun⟩ := clocked (draw_cont hb) hne
  rw [← hB] at hrun
  refine ⟨ψ, hc, hm.strictMono_of_injective fun u v huv => ?_, hs, hrun⟩
  by_contra hne'
  wlog hlt : u < v generalizing u v
  · exact this v u huv.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne'))
  refine draw_still hb (v₁ := u) (v₂ := v) u.2.1 hlt v.2.2 (p := draw b u) fun x hx => ?_
  have hxI : x ∈ unitInterval := ⟨u.2.1.trans hx.1, hx.2.trans v.2.2⟩
  have h1 : ψ u ≤ ψ ⟨x, hxI⟩ := hm (show u ≤ ⟨x, hxI⟩ from hx.1)
  have h2 : ψ ⟨x, hxI⟩ ≤ ψ v := hm (show (⟨x, hxI⟩ : I) ≤ v from hx.2)
  rw [← huv] at h2
  rw [← hrun ⟨x, hxI⟩, le_antisymm h2 h1]
  exact hrun u

/-- The part of a drawn line after the time `T` of its curve, read from the parameter of the part. -/
theorem tail_clock {b : Passage} (hb : ProperLine b.pos) {B : Curve} (hB : B = Curve.ofFun (draw b))
    {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) (hne : B.run T ≠ pole) :
    ∃ g : I → I, ∃ β : I, Continuous g ∧ StrictMono g ∧ g 0 = β ∧ g 1 = 1 ∧ (β : ℝ) < 1 ∧
      (∀ v : I, β ≤ v → ∃ w, g w = v) ∧
      (∀ w : I, (B.part T 1).run w = draw b (g w)) ∧
      (∀ v : I, v < β → ∃ t ∈ Icc (0 : ℝ) T, draw b v = B.run t) := by
  obtain ⟨ψ, ψc, ψm, ψs, ψrun⟩ := draw_clock hb hB
  set E : I ≃o I := StrictMono.orderIsoOfSurjective ψ ψm ψs with hE
  have Eψ : ∀ u, E u = ψ u := fun u => rfl
  have ψE : ∀ u, ψ (E.symm u) = u := fun u => by rw [← Eψ]; exact E.apply_symm_apply u
  have run_eq : ∀ t : I, B.run t = draw b (E.symm t) := fun t => by
    rw [← ψrun, ψE]
  have E1 : E.symm 1 = 1 := by
    have : E 1 = 1 := by
      refine le_antisymm (E 1).2.2 ?_
      have h := E.monotone (show E.symm 1 ≤ 1 from (E.symm 1).2.2)
      rwa [E.apply_symm_apply] at h
    rw [E.symm_apply_eq, this]
  -- the affine map of the part
  have hm : ∀ u : I, T + (1 - T) * (u : ℝ) ∈ unitInterval := fun u => by
    have h0 := u.2.1
    have h1 := u.2.2
    have h2 := hT.1
    have h3 := hT.2
    constructor
    · nlinarith
    · nlinarith
  set m : I → I := fun u => ⟨_, hm u⟩ with hmdef
  have mm : StrictMono m := fun u v huv => by
    show T + (1 - T) * (u : ℝ) < T + (1 - T) * (v : ℝ)
    have : (u : ℝ) < v := huv
    have := hT.2
    nlinarith
  have mc : Continuous m := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have m1 : m 1 = 1 := Subtype.ext (by
    show T + (1 - T) * 1 = 1
    ring)
  set F : ℝ → Sph := fun s => B.run (T + (1 - T) * s) with hF
  have hFc : ContinuousOn F unitInterval :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run B).comp (by fun_prop)).continuousOn
  have hFne : F 1 ≠ F 0 := by
    have h1 : F 1 = pole := by
      show B.run (T + (1 - T) * 1) = pole
      have : T + (1 - T) * 1 = ((1 : I) : ℝ) := by
        show _ = (1 : ℝ)
        ring
      rw [this, run_eq, E1]
      exact draw_one b
    have h0 : F 0 = B.run T := by
      show B.run (T + (1 - T) * 0) = B.run T
      congr 1; ring
    rw [h1, h0]; exact hne.symm
  have hpart : B.part T 1 = Curve.ofFun F := rfl
  obtain ⟨φ, φc, φm, -, φs, φrun⟩ := clocked hFc hFne
  rw [← hpart] at φrun
  have Frun : ∀ u : I, F u = draw b (E.symm (m u)) := fun u => run_eq (m u)
  have φi : Injective φ := by
    intro u v huv
    by_contra hne'
    wlog hlt : u < v generalizing u v
    · exact this huv.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne'))
    have hlt' : E.symm (m u) < E.symm (m v) := E.symm.strictMono (mm hlt)
    refine draw_still hb (v₁ := E.symm (m u)) (v₂ := E.symm (m v)) (E.symm (m u)).2.1 hlt'
      (E.symm (m v)).2.2 (p := F u) fun x hx => ?_
    have hxI : x ∈ unitInterval := ⟨(E.symm (m u)).2.1.trans hx.1, hx.2.trans (E.symm (m v)).2.2⟩
    have h1 : m u ≤ E ⟨x, hxI⟩ := by
      have := E.monotone (show E.symm (m u) ≤ ⟨x, hxI⟩ from hx.1)
      rwa [E.apply_symm_apply] at this
    have h2 : E ⟨x, hxI⟩ ≤ m v := by
      have := E.monotone (show (⟨x, hxI⟩ : I) ≤ E.symm (m v) from hx.2)
      rwa [E.apply_symm_apply] at this
    -- the time `x` is the time of a parameter between `u` and `v`
    have h3 : (m u : ℝ) ≤ E ⟨x, hxI⟩ := h1
    have h4 : (E ⟨x, hxI⟩ : ℝ) ≤ m v := h2
    change T + (1 - T) * (u : ℝ) ≤ (E ⟨x, hxI⟩ : ℝ) at h3
    change (E ⟨x, hxI⟩ : ℝ) ≤ T + (1 - T) * (v : ℝ) at h4
    have hT1 : 0 < 1 - T := sub_pos.2 hT.2
    set y : ℝ := ((E ⟨x, hxI⟩ : ℝ) - T) / (1 - T) with hy
    have hyu : (u : ℝ) ≤ y := by
      rw [hy, le_div_iff₀ hT1]; nlinarith
    have hyv : y ≤ v := by
      rw [hy, div_le_iff₀ hT1]; nlinarith
    have hyI : y ∈ unitInterval := ⟨u.2.1.trans hyu, hyv.trans v.2.2⟩
    have hmy : m ⟨y, hyI⟩ = E ⟨x, hxI⟩ := Subtype.ext (by
      show T + (1 - T) * y = _
      rw [hy, mul_div_cancel₀ _ hT1.ne']; ring)
    have e1 : φ ⟨y, hyI⟩ = φ u := by
      have a1 : φ u ≤ φ ⟨y, hyI⟩ := φm (show u ≤ ⟨y, hyI⟩ from hyu)
      have a2 : φ ⟨y, hyI⟩ ≤ φ v := φm (show (⟨y, hyI⟩ : I) ≤ v from hyv)
      rw [← huv] at a2
      exact le_antisymm a2 a1
    have e2 : F y = F u := by
      have r1 := φrun ⟨y, hyI⟩
      rw [e1, φrun u] at r1
      exact r1.symm
    have e3 : F y = draw b x := by
      rw [show F y = draw b (E.symm (m ⟨y, hyI⟩)) from Frun ⟨y, hyI⟩, hmy, E.symm_apply_apply]
    exact e3.symm.trans e2
  set G : I ≃o I := StrictMono.orderIsoOfSurjective φ (φm.strictMono_of_injective φi) φs with hG
  have φG : ∀ u, φ (G.symm u) = u := fun u => G.apply_symm_apply u
  have G0 : G.symm 0 = 0 := by
    have : G 0 = 0 := by
      refine le_antisymm ?_ (G 0).2.1
      have h := G.monotone (show (0 : I) ≤ G.symm 0 from (G.symm 0).2.1)
      rwa [G.apply_symm_apply] at h
    rw [G.symm_apply_eq, this]
  have G1 : G.symm 1 = 1 := by
    have : G 1 = 1 := by
      refine le_antisymm (G 1).2.2 ?_
      have h := G.monotone (show G.symm 1 ≤ 1 from (G.symm 1).2.2)
      rwa [G.apply_symm_apply] at h
    rw [G.symm_apply_eq, this]
  refine ⟨fun w => E.symm (m (G.symm w)), E.symm (m 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact E.symm.continuous.comp (mc.comp G.symm.continuous)
  · exact E.symm.strictMono.comp (mm.comp G.symm.strictMono)
  · simp only [G0]
  · simp only [G1, m1, E1]
  · have : E.symm (m 0) < E.symm (m 1) := E.symm.strictMono (mm (show (0 : I) < 1 from zero_lt_one))
    rw [m1, E1] at this
    exact this
  · intro v hv
    have hTv : T ≤ (E v : ℝ) := by
      have := E.monotone hv
      rw [E.apply_symm_apply] at this
      change T + (1 - T) * 0 ≤ (E v : ℝ) at this
      simpa using this
    have hT1 : 0 < 1 - T := sub_pos.2 hT.2
    have hyI : ((E v : ℝ) - T) / (1 - T) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.2 hTv) hT1.le,
        (div_le_one hT1).2 (sub_le_sub_right (E v).2.2 _)⟩
    have hmy : m ⟨_, hyI⟩ = E v := Subtype.ext (by
      show T + (1 - T) * (((E v : ℝ) - T) / (1 - T)) = _
      rw [mul_div_cancel₀ _ hT1.ne']; ring)
    refine ⟨G ⟨_, hyI⟩, ?_⟩
    simp only [G.symm_apply_apply, hmy, E.symm_apply_apply]
  · intro w
    have := φrun (G.symm w)
    rw [φG] at this
    exact this.trans (Frun _)
  · intro v hv
    have hvT : (E v : ℝ) < T := by
      have := E.strictMono hv
      rw [E.apply_symm_apply] at this
      change (E v : ℝ) < T + (1 - T) * 0 at this
      simpa using this
    refine ⟨E v, ⟨(E v).2.1, hvT.le⟩, ?_⟩
    rw [run_eq, E.symm_apply_apply]

/-- The origin is in the filled stub. -/
theorem zero_mem_hull {A : Curve} {a : Passage} (hg : stubGeometry A) (hal : a.lifts A) (s : ℝ) :
    pt 0 ∈ stubHull (orderedPrefix A s) := by
  obtain ⟨⟨-, ac, ai, alo, ahi⟩, hap⟩ := hal
  have ha : ProperLine a.pos := ⟨ac, ai, alo, ahi⟩
  have hp : A = Curve.ofFun (draw a) := map_eq ha hap
  have hne : draw a 1 ≠ draw a 0 := by
    rw [draw_one, draw_zero]; exact OnePoint.infty_ne_coe 0
  obtain ⟨φ, -, -, φ0, -, φrun⟩ := clocked (draw_cont ha) hne
  rw [← hp] at φrun
  obtain ⟨T, hTI, hT⟩ := IGBlueprint.Lib.N77_5RayMeas.prefix_nonempty hg s
  replace hT : A.part 0 T = orderedPrefix A s := hT
  have hmem : pt 0 ∈ (orderedPrefix A s).trace := by
    rw [← hT, IGBlueprint.Lib.N15_1.trace_part _ le_rfl hTI.1 hTI.2]
    refine ⟨0, ⟨le_rfl, hTI.1⟩, ?_⟩
    have h := φrun 0
    rw [φ0] at h
    simp only [Set.Icc.coe_zero, draw_zero] at h
    exact h
  exact fun hV => connectedComponentIn_subset _ _ hV hmem

/-! ### The theorem -/

theorem same (A B₁ B₂ : Curve) (a b₁ b₂ : Passage) (s : ℝ) (hg : stubGeometry A)
    (o₁ : orderedLifts a b₁ (A, B₁)) (o₂ : orderedLifts a b₂ (A, B₂))
    (T₁ T₂ : ℝ) (h₁ : T₁ ∈ Ico (0 : ℝ) 1) (h₂ : T₂ ∈ Ico (0 : ℝ) 1)
    (i₁ : ∀ t ∈ Icc (0 : ℝ) T₁, B₁.run t ∈ stubHull (orderedPrefix A s))
    (i₂ : ∀ t ∈ Icc (0 : ℝ) T₂, B₂.run t ∈ stubHull (orderedPrefix A s))
    (tail : B₁.part T₁ 1 = B₂.part T₂ 1)
    (z0 : ℂ) (hz : pt (Complex.exp z0) ∉ stubHull (orderedPrefix A s))
    (l : Lens) (hzl : z0 ∈ points l.dom) :
    (l.incident a b₁ → l.incident a b₂) ∧
      (l.incident b₁ (a.translate 1) → l.incident b₂ (a.translate 1)) := by
  set P := orderedPrefix A s with hP
  set V := connectedComponentIn P.traceᶜ pole with hVdef
  obtain ⟨hal, hbl₁, hord₁⟩ := o₁
  obtain ⟨-, hbl₂, hord₂⟩ := o₂
  set c := a.translate 1 with hcdef
  have three : ∀ (b : Passage) (B : Curve), b.lifts B →
      (∀ i : ℤ, (a.translate i).lower (b.translate i) ∧ (b.translate i).lower (a.translate (i+1)) ∧
        ¬(a.translate i).sharedAny (b.translate i) ∧ ¬(b.translate i).sharedAny (a.translate (i+1)) ∧
        logPartition (a.translate i) (b.translate i) (a.translate (i+1))) →
      a.lifts A → Three a b c ∧ B = Curve.ofFun (draw b) := by
    intro b B hbl hord hal
    have h0 := hord 0
    simp only [translate_zero, zero_add] at h0
    obtain ⟨hab, hbc, nab, nbc, -⟩ := h0
    obtain ⟨⟨aI, ac, ai, alo, ahi⟩, -⟩ := hal
    obtain ⟨⟨bI, bc', bi, blo, bhi⟩, hbp⟩ := hbl
    have ha : ProperLine a.pos := ⟨ac, ai, alo, ahi⟩
    have hb : ProperLine b.pos := ⟨bc', bi, blo, bhi⟩
    have hc : ProperLine c.pos := IGBlueprint.Lib.N29_2.properLine_deck ha 1
    exact ⟨⟨ha, hb, hc, aI, bI, aI, rfl, hab, hbc, nab, nbc⟩, map_eq hb hbp⟩
  have ord₁ : ∀ i : ℤ, (a.translate i).lower (b₁.translate i) ∧
      (b₁.translate i).lower (a.translate (i+1)) ∧
      ¬(a.translate i).sharedAny (b₁.translate i) ∧
      ¬(b₁.translate i).sharedAny (a.translate (i+1)) ∧
      logPartition (a.translate i) (b₁.translate i) (a.translate (i+1)) := hord₁
  have ord₂ : ∀ i : ℤ, (a.translate i).lower (b₂.translate i) ∧
      (b₂.translate i).lower (a.translate (i+1)) ∧
      ¬(a.translate i).sharedAny (b₂.translate i) ∧
      ¬(b₂.translate i).sharedAny (a.translate (i+1)) ∧
      logPartition (a.translate i) (b₂.translate i) (a.translate (i+1)) := hord₂
  obtain ⟨t₁', q₁⟩ := three b₁ B₁ hbl₁ ord₁ hal
  obtain ⟨t₂', q₂⟩ := three b₂ B₂ hbl₂ ord₂ hal
  have ha := t₁'.ha
  have hc := t₁'.hc
  have aI : a.I = univ := t₁'.aI
  have part₁ := ord₁ 0
  simp only [translate_zero, zero_add] at part₁
  obtain ⟨-, -, -, -, -, -, -, hbij, -⟩ := part₁
  -- the exterior of the prefix
  have hp : A = Curve.ofFun (draw a) := map_eq ha hal.2
  have hne : draw a 1 ≠ draw a 0 := by
    rw [draw_one, draw_zero]; exact OnePoint.infty_ne_coe 0
  obtain ⟨φ, -, -, -, φs, φrun⟩ := clocked (draw_cont ha) hne
  rw [← hp] at φrun
  obtain ⟨T, hTI, hT⟩ := IGBlueprint.Lib.N77_5RayMeas.prefix_nonempty hg s
  replace hT : A.part 0 T = P := hT
  have htrP : P.trace = A.run '' Icc 0 T := by
    rw [← hT]; exact IGBlueprint.Lib.N15_1.trace_part _ le_rfl hTI.1 hTI.2
  have hPc : IsClosed P.trace := by
    rw [htrP]
    exact (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)).isClosed
  have hPa : ∀ p ∈ P.trace, ∃ u ∈ unitInterval, draw a u = p := by
    intro p hp'
    rw [htrP] at hp'
    obtain ⟨r, hr, e⟩ := hp'
    have hrI : r ∈ unitInterval := ⟨hr.1, hr.2.trans hTI.2⟩
    obtain ⟨u, hu⟩ := φs ⟨r, hrI⟩
    exact ⟨u, u.2, by rw [← φrun u, hu]; exact e⟩
  have hz0V : pt (Complex.exp z0) ∈ V := not_not.1 hz
  have hpole : pole ∈ V :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hz0V⟩)
  have hVo : IsOpen V := hPc.isOpen_compl.connectedComponentIn
  -- the gap between the first line and its translate avoids the prefix
  have avoid : ∀ z ∈ Gap a.pos c.pos, pt (Complex.exp z) ∉ P.trace := by
    intro z hzg hmem
    have hslit : Complex.exp z ∈ a.slitRegion := hbij.mapsTo hzg
    obtain ⟨u, huI, e'⟩ := hPa _ hmem
    rcases eq_or_lt_of_le huI.1 with h | h
    · rw [← h, draw_zero] at e'
      exact hslit (Or.inl (OnePoint.coe_injective e').symm)
    rcases eq_or_lt_of_le huI.2 with h' | h'
    · rw [h', draw_one] at e'
      exact OnePoint.infty_ne_coe _ e'
    · rw [draw_mid a ⟨h, h'⟩] at e'
      exact hslit (Or.inr ⟨_, mem_range_self _, OnePoint.coe_injective e'⟩)
  have exterior : ∀ S : Set ℂ, IsPreconnected S → z0 ∈ S → S ⊆ Gap a.pos c.pos →
      ∀ z ∈ S, pt (Complex.exp z) ∈ V := by
    intro S hS h0 hsub z hzS
    have himg : IsPreconnected ((fun z => pt (Complex.exp z)) '' S) :=
      hS.image _ (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn
    have h1 := himg.subset_connectedComponentIn (mem_image_of_mem _ h0)
      (show (fun z => pt (Complex.exp z)) '' S ⊆ P.traceᶜ from by
        rintro _ ⟨y, hy, rfl⟩; exact avoid y (hsub hy))
    rw [← connectedComponentIn_eq hz0V] at h1
    exact h1 (mem_image_of_mem _ hzS)
  -- the two tails
  have hne₁ : B₁.run T₁ ≠ pole := fun e =>
    i₁ T₁ (right_mem_Icc.2 h₁.1) (e.symm ▸ hpole)
  have hne₂ : B₂.run T₂ ≠ pole := fun e =>
    i₂ T₂ (right_mem_Icc.2 h₂.1) (e.symm ▸ hpole)
  obtain ⟨g₁, β₁, gc₁, gm₁, g10, g11, β1lt, gs₁, grun₁, gpre₁⟩ := tail_clock t₁'.hb q₁ h₁ hne₁
  obtain ⟨g₂, β₂, gc₂, gm₂, g20, g21, β2lt, gs₂, grun₂, gpre₂⟩ := tail_clock t₂'.hb q₂ h₂ hne₂
  have hdraw : ∀ w : I, draw b₁ (g₁ w) = draw b₂ (g₂ w) := fun w => by
    rw [← grun₁, ← grun₂, tail]
  -- the inner parameters
  have inner : ∀ (g : I → I) (β : I), StrictMono g → g 0 = β → g 1 = 1 →
      ∀ w : I, (w : ℝ) ∈ Ioo (0 : ℝ) 1 → (g w : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    intro g β gm g0 g1 w hw
    have h0 : g 0 < g w := gm (show (0 : I) < w from hw.1)
    have h1 : g w < g 1 := gm (show w < (1 : I) from hw.2)
    rw [g1] at h1
    exact ⟨(g 0).2.1.trans_lt h0, h1⟩
  set S : Set I := {w | (w : ℝ) ∈ Ioo (0 : ℝ) 1} with hS
  have hSc : IsPreconnected S := by
    have : ((↑) : I → ℝ) '' S = Ioo 0 1 := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hx; exact ⟨⟨x, Ioo_subset_Icc_self hx⟩, hx, rfl⟩
    have h2 : IsPreconnected (((↑) : I → ℝ) '' S) := this ▸ isPreconnected_Ioo
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).1 h2
  set δ : I → ℂ := fun w => b₂.pos (lt (g₂ w)) - b₁.pos (lt (g₁ w)) with hδ
  have hposc : ∀ (b : Passage), ProperLine b.pos → ∀ (g : I → I) (β : I), Continuous g →
      StrictMono g → g 0 = β → g 1 = 1 → ContinuousOn (fun w => b.pos (lt (g w))) S := by
    intro b hb g β gc gm g0 g1
    refine hb.cont.comp_continuousOn (lt_cont.comp (continuous_subtype_val.comp gc).continuousOn ?_)
    exact fun w hw => inner g β gm g0 g1 w hw
  have δc : ContinuousOn δ S :=
    (hposc b₂ t₂'.hb g₂ β₂ gc₂ gm₂ g20 g21).sub (hposc b₁ t₁'.hb g₁ β₁ gc₁ gm₁ g10 g11)
  have δval : ∀ w ∈ S, ∃ n : ℤ, δ w = n * (2 * (Real.pi : ℂ) * Complex.I) := by
    intro w hw
    have h := hdraw w
    rw [draw_mid b₁ (inner g₁ β₁ gm₁ g10 g11 w hw), draw_mid b₂ (inner g₂ β₂ gm₂ g20 g21 w hw)] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h).symm
    exact ⟨n, by simp only [hδ]; rw [hn]; ring⟩
  have mhalf : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  set w₂ : I := ⟨1 / 2, mhalf⟩ with hw₂
  have w₂S : w₂ ∈ S := by
    show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
    norm_num
  obtain ⟨n, hn⟩ := δval w₂ w₂S
  have δconst : ∀ w ∈ S, δ w = δ w₂ := by
    intro w hw
    have hcount : (δ '' S).Countable := by
      refine (countable_range fun m : ℤ => (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨m, hm⟩ := δval x hx
      exact ⟨m, hm.symm⟩
    exact (hcount.isTotallyDisconnected _ subset_rfl (hSc.image _ δc))
      (mem_image_of_mem _ hw) (mem_image_of_mem _ w₂S)
  -- the two lifts of the tail are not apart by a turn
  have mono : ∀ i j : ℤ, i ≤ j → (a.translate i).below ⊆ (a.translate j).below ∧
      (a.translate j).above ⊆ (a.translate i).above := by
    intro i j hij
    induction j, hij using Int.le_induction with
    | base => exact ⟨subset_rfl, subset_rfl⟩
    | succ k _ ih =>
      obtain ⟨x1, x2, -⟩ := ord₁ k
      exact ⟨ih.1.trans (x1.1.trans x2.1), (x2.2.1.trans x1.2.1).trans ih.2⟩
  have hn0 : n = 0 := by
    by_contra hn0
    obtain ⟨σ₁, σ₂, hσ, hin⟩ := lt_interval (r₀ := β₁) (r₁ := 1) β₁.2.1 β1lt le_rfl
    obtain ⟨σ, hσm, hgap⟩ := b_in_gap t₁' hσ
    obtain ⟨v, hv, hv01, hvσ⟩ := hin σ hσm
    have hvI : v ∈ unitInterval := Ioo_subset_Icc_self hv01
    obtain ⟨w, hw⟩ := gs₁ ⟨v, hvI⟩ (show β₁ ≤ ⟨v, hvI⟩ from hv.1.le)
    have hwS : w ∈ S := by
      show (w : ℝ) ∈ Ioo (0 : ℝ) 1
      refine ⟨lt_of_le_of_ne w.2.1 fun e => ?_, lt_of_le_of_ne w.2.2 fun e => ?_⟩
      · have : w = 0 := Subtype.ext e.symm
        rw [this, g10] at hw
        have h' : (β₁ : ℝ) = v := congrArg Subtype.val hw
        exact hv.1.ne h'
      · have : w = 1 := Subtype.ext e
        rw [this, g11] at hw
        have h' : (1 : ℝ) = v := congrArg Subtype.val hw
        exact hv.2.ne h'.symm
    have e1 : b₂.pos (lt (g₂ w)) = IGBlueprint.deck n (b₁.pos σ) := by
      have h := δconst w hwS
      rw [hn] at h
      have hv' : (g₁ w : ℝ) = v := congrArg Subtype.val hw
      simp only [hδ, hv', hvσ] at h
      rw [sub_eq_iff_eq_add.1 h]
      unfold IGBlueprint.deck
      simp [fullTurn]; ring
    have hmem : b₁.pos σ ∈ range (b₂.translate (-n)).pos := by
      refine ⟨lt (g₂ w), ?_⟩
      show IGBlueprint.deck (-n) (b₂.pos (lt (g₂ w))) = b₁.pos σ
      rw [e1]
      unfold IGBlueprint.deck
      push_cast; ring
    obtain ⟨x1, x2, -⟩ := ord₂ (-n)
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have h3 : b₁.pos σ ∈ closure (a.translate 1).above :=
        closure_mono (mono 1 (-n) (by omega)).2 (x1.2.2.2 hmem)
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h3 _ hc.sides.2.1 hgap.2
      exact disjoint_left.1 hc.sides.2.2.1 hy2 hy1
    · have h3 : b₁.pos σ ∈ closure (a.translate 0).below :=
        closure_mono (mono (-n + 1) 0 (by omega)).1 (x2.2.2.1 hmem)
      rw [translate_zero] at h3
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h3 _ ha.sides.1 hgap.1
      exact disjoint_left.1 ha.sides.2.2.1 hy1 hy2
  -- the two packed lines agree after the access
  have agreeS : ∀ w ∈ S, b₂.pos (lt (g₂ w)) = b₁.pos (lt (g₁ w)) := by
    intro w hw
    have h := δconst w hw
    rw [hn, hn0] at h
    simp only [Int.cast_zero, zero_mul, hδ, sub_eq_zero] at h
    exact h
  have agree : ∀ w : I, lineArc b₂.pos (g₂ w) = lineArc b₁.pos (g₁ w) := by
    have hc' : ∀ (b : Passage), ProperLine b.pos → ∀ (g : I → I), Continuous g →
        Continuous fun w : I => lineArc b.pos (g w) := by
      intro b hb g gc
      exact (lineArc_continuousOn hb).comp_continuous (continuous_subtype_val.comp gc)
        fun w => (g w).2
    have heq : EqOn (fun w : I => lineArc b₂.pos (g₂ w)) (fun w : I => lineArc b₁.pos (g₁ w)) S := by
      intro w hw
      have h1 := inner g₁ β₁ gm₁ g10 g11 w hw
      have h2 := inner g₂ β₂ gm₂ g20 g21 w hw
      show lineArc b₂.pos (g₂ w) = lineArc b₁.pos (g₁ w)
      unfold lineArc
      rw [if_neg (not_le.2 h2.1), if_neg (not_le.2 h2.2), if_neg (not_le.2 h1.1),
        if_neg (not_le.2 h1.2), agreeS w hw]
    have hd : Dense S := by
      intro w
      rw [closure_subtype]
      have : ((↑) : I → ℝ) '' S = Ioo 0 1 := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, Ioo_subset_Icc_self hx⟩, hx, rfl⟩
      rw [this, closure_Ioo zero_ne_one]
      exact w.2
    exact fun w => congrFun ((hc' b₂ t₂'.hb g₂ gc₂).ext_on hd (hc' b₁ t₁'.hb g₁ gc₁) heq) w
  -- outside the exterior before the access
  have pre : ∀ (b : Passage) (B : Curve) (Tb : ℝ) (β : I),
      (∀ t ∈ Icc (0 : ℝ) Tb, B.run t ∈ stubHull P) →
      (∀ v : I, v < β → ∃ t ∈ Icc (0 : ℝ) Tb, draw b v = B.run t) →
      ∀ v : I, v < β → draw b v ∉ V := by
    intro b B Tb β i gpre v hv
    obtain ⟨t, ht, e⟩ := gpre v hv
    rw [e]; exact i t ht
  -- points of the second lines in the exterior
  have cross₂ : ∀ z ∈ range b₂.pos, pt (Complex.exp z) ∈ V → z ∈ range b₁.pos := by
    rintro _ ⟨σ, rfl⟩ hV
    obtain ⟨v, hv, hvσ⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt σ
    have hvI : v ∈ unitInterval := Ioo_subset_Icc_self hv
    have hβ : β₂ ≤ ⟨v, hvI⟩ := by
      refine not_lt.1 fun h => pre b₂ B₂ T₂ β₂ i₂ gpre₂ _ h ?_
      show draw b₂ v ∈ V
      rw [draw_mid b₂ hv, hvσ]; exact hV
    obtain ⟨w, hw⟩ := gs₂ _ hβ
    have h := agree w
    rw [hw] at h
    have e2 : lineArc b₂.pos v = pk (b₂.pos σ) := by
      unfold lineArc
      rw [if_neg (not_le.2 hv.1), if_neg (not_le.2 hv.2), hvσ]
    change lineArc b₂.pos v = _ at h
    rw [e2] at h
    have hu : (g₁ w : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      have hD : pk (b₂.pos σ) ≠ -1 ∧ pk (b₂.pos σ) ≠ 1 := by
        have h1 := lineArc_injOn t₂'.hb hvI ⟨le_rfl, zero_le_one⟩
        have h2 := lineArc_injOn t₂'.hb hvI ⟨zero_le_one, le_rfl⟩
        constructor
        · intro e
          exact hv.1.ne' (h1 (by rw [e2, e, lineArc_zero]))
        · intro e
          exact hv.2.ne (h2 (by rw [e2, e, lineArc_one]))
      refine ⟨lt_of_le_of_ne (g₁ w).2.1 fun e => ?_, lt_of_le_of_ne (g₁ w).2.2 fun e => ?_⟩
      · rw [← e, lineArc_zero] at h; exact hD.1 h
      · rw [e, lineArc_one] at h; exact hD.2 h
    have e1 : lineArc b₁.pos (g₁ w) = pk (b₁.pos (lt (g₁ w))) := by
      unfold lineArc
      rw [if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]
    rw [e1] at h
    exact ⟨_, pk_injective h.symm⟩
  have cross₁ : ∀ z ∈ range b₁.pos, pt (Complex.exp z) ∈ V → z ∈ range b₂.pos := by
    rintro _ ⟨σ, rfl⟩ hV
    obtain ⟨v, hv, hvσ⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt σ
    have hvI : v ∈ unitInterval := Ioo_subset_Icc_self hv
    have hβ : β₁ ≤ ⟨v, hvI⟩ := by
      refine not_lt.1 fun h => pre b₁ B₁ T₁ β₁ i₁ gpre₁ _ h ?_
      show draw b₁ v ∈ V
      rw [draw_mid b₁ hv, hvσ]; exact hV
    obtain ⟨w, hw⟩ := gs₁ _ hβ
    have h := agree w
    rw [hw] at h
    have e1 : lineArc b₁.pos v = pk (b₁.pos σ) := by
      unfold lineArc
      rw [if_neg (not_le.2 hv.1), if_neg (not_le.2 hv.2), hvσ]
    change _ = lineArc b₁.pos v at h
    rw [e1] at h
    have hu : (g₂ w : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      have hD : pk (b₁.pos σ) ≠ -1 ∧ pk (b₁.pos σ) ≠ 1 := by
        have h1 := lineArc_injOn t₁'.hb hvI ⟨le_rfl, zero_le_one⟩
        have h2 := lineArc_injOn t₁'.hb hvI ⟨zero_le_one, le_rfl⟩
        constructor
        · intro e
          exact hv.1.ne' (h1 (by rw [e1, e, lineArc_zero]))
        · intro e
          exact hv.2.ne (h2 (by rw [e1, e, lineArc_one]))
      refine ⟨lt_of_le_of_ne (g₂ w).2.1 fun e => ?_, lt_of_le_of_ne (g₂ w).2.2 fun e => ?_⟩
      · rw [← e, lineArc_zero] at h; exact hD.1 h.symm
      · rw [e, lineArc_one] at h; exact hD.2 h.symm
    have e2 : lineArc b₂.pos (g₂ w) = pk (b₂.pos (lt (g₂ w))) := by
      unfold lineArc
      rw [if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]
    rw [e2] at h
    exact ⟨_, pk_injective h⟩
  -- the wall on the second line is after the access
  have after : ∀ U : Set ℂ, U ⊆ Gap a.pos c.pos → (∀ z ∈ U, pt (Complex.exp z) ∈ V) →
      ∀ r₀ r₁ : ℝ, 0 ≤ r₀ → r₀ < r₁ → r₁ ≤ 1 →
      (∀ v ∈ Ioo r₀ r₁, v ∈ Ioo (0 : ℝ) 1 → b₁.pos (lt v) ∈ closure U) → (β₁ : ℝ) ≤ r₀ := by
    intro U _ hUV r₀ r₁ r0 r01 r1 hcl
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨σ₁, σ₂, hσ, hin⟩ := lt_interval (r₀ := r₀) (r₁ := min r₁ β₁) r0 (lt_min r01 hlt)
      ((min_le_left _ _).trans r1)
    obtain ⟨σ, hσm, hgap⟩ := b_in_gap t₁' hσ
    obtain ⟨v, hv, hv01, hvσ⟩ := hin σ hσm
    have hvI : v ∈ unitInterval := Ioo_subset_Icc_self hv01
    have hvβ : (⟨v, hvI⟩ : I) < β₁ := hv.2.trans_le (min_le_right _ _)
    have h1 : b₁.pos σ ∈ closure U :=
      hvσ ▸ hcl v ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩ hv01
    have h2 : pt (Complex.exp (b₁.pos σ)) ∈ closure V := by
      have h3 := mem_closure_image
        (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousAt h1
      refine closure_mono ?_ h3
      rintro _ ⟨y, hy, rfl⟩; exact hUV y hy
    have h4 : pt (Complex.exp (b₁.pos σ)) ∉ V := by
      have := pre b₁ B₁ T₁ β₁ i₁ gpre₁ _ hvβ
      change draw b₁ v ∉ V at this
      rwa [draw_mid b₁ hv01, hvσ] at this
    set C := connectedComponentIn P.traceᶜ (pt (Complex.exp (b₁.pos σ))) with hC
    have hCo : IsOpen C := hPc.isOpen_compl.connectedComponentIn
    have hyC : pt (Complex.exp (b₁.pos σ)) ∈ C := mem_connectedComponentIn (avoid _ hgap)
    obtain ⟨y, hyC', hyV⟩ := mem_closure_iff.1 h2 _ hCo hyC
    have hCV : C = V := by
      rw [hC, connectedComponentIn_eq hyC', hVdef, ← connectedComponentIn_eq hyV]
    exact h4 (hCV ▸ hyC)
  -- the wall on the second line is carried over
  have carry : ∀ r₀ r₁ : ℝ, (β₁ : ℝ) ≤ r₀ → r₀ < r₁ → r₁ ≤ 1 →
      ∃ r₀' r₁', r₀' ∈ unitInterval ∧ r₁' ∈ unitInterval ∧ r₀' < r₁' ∧
        lineArc b₂.pos r₀' = lineArc b₁.pos r₀ ∧ lineArc b₂.pos r₁' = lineArc b₁.pos r₁ ∧
        lineArc b₂.pos '' Ioo r₀' r₁' = lineArc b₁.pos '' Ioo r₀ r₁ := by
    intro r₀ r₁ rβ r01 r1
    have r0I : r₀ ∈ unitInterval := ⟨β₁.2.1.trans rβ, r01.le.trans r1⟩
    have r1I : r₁ ∈ unitInterval := ⟨r0I.1.trans r01.le, r1⟩
    obtain ⟨w₀, hw₀⟩ := gs₁ ⟨r₀, r0I⟩ (show β₁ ≤ ⟨r₀, r0I⟩ from rβ)
    obtain ⟨w₁, hw₁⟩ := gs₁ ⟨r₁, r1I⟩ (show β₁ ≤ ⟨r₁, r1I⟩ from rβ.trans r01.le)
    have hww : w₀ < w₁ := gm₁.lt_iff_lt.1 (by rw [hw₀, hw₁]; exact r01)
    have e0 : lineArc b₂.pos (g₂ w₀) = lineArc b₁.pos r₀ := by rw [agree, hw₀]
    have e1 : lineArc b₂.pos (g₂ w₁) = lineArc b₁.pos r₁ := by rw [agree, hw₁]
    refine ⟨g₂ w₀, g₂ w₁, (g₂ w₀).2, (g₂ w₁).2, gm₂ hww, e0, e1, ?_⟩
    have img : ∀ (g : I → I) (β : I), StrictMono g → g 0 = β → (∀ v : I, β ≤ v → ∃ w, g w = v) →
        ∀ e : ℝ → ℂ, lineArc e '' Ioo (g w₀ : ℝ) (g w₁) =
          (fun w : I => lineArc e (g w)) '' Ioo w₀ w₁ := by
      intro g β gm g0 gs e
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        have xI : x ∈ unitInterval := ⟨(g w₀).2.1.trans hx.1.le, hx.2.le.trans (g w₁).2.2⟩
        have hβx : β ≤ ⟨x, xI⟩ := by
          have h1 : β ≤ g w₀ := g0 ▸ gm.monotone (show (0 : I) ≤ w₀ from w₀.2.1)
          exact h1.trans (show g w₀ ≤ ⟨x, xI⟩ from hx.1.le)
        obtain ⟨w, hw⟩ := gs _ hβx
        refine ⟨w, ⟨gm.lt_iff_lt.1 ?_, gm.lt_iff_lt.1 ?_⟩, ?_⟩
        · rw [hw]; exact hx.1
        · rw [hw]; exact hx.2
        · show lineArc e (g w) = lineArc e x
          rw [hw]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨g w, ⟨gm hw.1, gm hw.2⟩, rfl⟩
    have i1 := img g₁ β₁ gm₁ g10 gs₁ b₁.pos
    rw [hw₀, hw₁] at i1
    change lineArc b₁.pos '' Ioo r₀ r₁ = _ at i1
    rw [img g₂ β₂ gm₂ g20 gs₂ b₂.pos, i1]
    exact image_congr fun w _ => agree w
  have hac : Below a.pos c.pos :=
    ⟨t₁'.ab.1.trans t₁'.bc.1, t₁'.bc.2.1.trans t₁'.ab.2.1⟩
  constructor
  · -- the lens between the first line and the second
    intro hl
    have hab : Below a.pos b₁.pos := ⟨t₁'.ab.1, t₁'.ab.2.1⟩
    obtain ⟨s₀, s₁, t₀, t₁, m, me, mx, mr⟩ := cell_of ha t₁'.hb hab hl
    obtain ⟨hv, ⟨z₁, hz₁, hU⟩, hw1, hw2, hbr, hbl'⟩ := hl
    set U := points l.dom with hUdef
    have hUpc : IsPreconnected U := hU ▸ isPreconnected_connectedComponentIn
    have hUg : U ⊆ a.gapRegion b₁ := hU ▸ connectedComponentIn_subset _ _
    have hUc : U ⊆ Gap a.pos c.pos := fun z hzU => ⟨(hUg hzU).1, t₁'.bc.1 (hUg hzU).2⟩
    have hUV := exterior U hUpc hzl hUc
    have hbcl : ∀ v ∈ Ioo t₀ t₁, v ∈ Ioo (0 : ℝ) 1 → b₁.pos (lt v) ∈ closure U :=
      fun v hv' hv01 => wall_closure ha t₁'.hb m mr hv01
        (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hv')))
    have hβ := after U hUc hUV t₀ t₁ m.t0 m.tlt m.t1 hbcl
    obtain ⟨r₀', r₁', r0I, r1I, r01, e0, e1, eimg⟩ := carry t₀ t₁ hβ m.tlt m.t1
    have hUb₂ : U ⊆ (range b₂.pos)ᶜ := fun z hzU hzb =>
      (hUg hzU).2 |> fun hdn => by
        have h1 : z ∈ (range b₁.pos)ᶜ := by
          rw [← t₁'.hb.sides.2.2.2.1]; exact Or.inr hdn
        exact h1 (cross₂ z hzb (hUV z hzU))
    have hUdn : U ⊆ downSet b₂.pos := by
      have h1 : U ⊆ upSet b₂.pos ∪ downSet b₂.pos := by
        rw [t₂'.hb.sides.2.2.2.1]; exact hUb₂
      rcases hUpc.subset_or_subset t₂'.hb.sides.1 t₂'.hb.sides.2.1 t₂'.hb.sides.2.2.1 h1 with
        h | h
      · exfalso
        obtain ⟨σ₁, σ₂, hσ, hin⟩ := lt_interval m.s0 m.slt m.s1
        refine t₂'.nab (shared_of t₂'.hb ha t₂'.bI aI hσ fun σ hσm => ?_).1
        obtain ⟨v, hv', hv01, hvσ⟩ := hin σ hσm
        have h2 : a.pos σ ∈ closure U := hvσ ▸ wall_closure ha t₁'.hb m mr hv01
          (Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hv')))
        exact closure_both t₂'.hb (closure_mono h h2) (t₂'.ab.2.2.1 (mem_range_self σ))
      · exact h
    have hUg₂ : U ⊆ a.gapRegion b₂ := fun z hzU => ⟨(hUg hzU).1, hUdn hzU⟩
    have hW : U = connectedComponentIn (a.gapRegion b₂) z0 := by
      refine Subset.antisymm (hUpc.subset_connectedComponentIn hzl hUg₂) ?_
      set W := connectedComponentIn (a.gapRegion b₂) z0 with hWdef
      have hUW : U ⊆ W := hUpc.subset_connectedComponentIn hzl hUg₂
      have hWg : W ⊆ a.gapRegion b₂ := connectedComponentIn_subset _ _
      have hWpc : IsPreconnected W := isPreconnected_connectedComponentIn
      have hWc : W ⊆ Gap a.pos c.pos := fun z hzW => ⟨(hWg hzW).1, t₂'.bc.1 (hWg hzW).2⟩
      have hWV := exterior W hWpc (hUW hzl) hWc
      have hWb₁ : W ⊆ upSet b₁.pos ∪ downSet b₁.pos := by
        rw [t₁'.hb.sides.2.2.2.1]
        intro z hzW hzb
        have h1 : z ∈ (range b₂.pos)ᶜ := by
          rw [← t₂'.hb.sides.2.2.2.1]; exact Or.inr (hWg hzW).2
        exact h1 (cross₁ z hzb (hWV z hzW))
      have hWdn : W ⊆ downSet b₁.pos := by
        rcases hWpc.subset_or_subset t₁'.hb.sides.1 t₁'.hb.sides.2.1 t₁'.hb.sides.2.2.1 hWb₁ with
          h | h
        · exact absurd (hUg hzl).2 (disjoint_left.1 t₁'.hb.sides.2.2.1 (h (hUW hzl)))
        · exact h
      have hWg₁ : W ⊆ a.gapRegion b₁ := fun z hzW => ⟨(hWg hzW).1, hWdn hzW⟩
      have h1 := hWpc.subset_connectedComponentIn (hUW hzl) hWg₁
      have h2 : connectedComponentIn (a.gapRegion b₁) z0 = U := by
        rw [hU] at hzl
        rw [hU, ← connectedComponentIn_eq hzl]
      rwa [h2] at h1
    have hprec : b₂.packedLine.precedes l.entry l.exit := by
      rw [me, mx, m.opening, m.closing, ← e0, ← e1]
      exact (precedes_iff t₂'.hb r0I r1I).2 r01.le
    have htr : (b₂.packedLine.between l.entry l.exit).openTrace = bank l.chart .left := by
      rw [← hbl', me, mx, m.opening, m.closing]
      have x := (between_eq t₁'.hb m.t0I m.t1I m.tlt).2
      have y := (between_eq t₂'.hb r0I r1I r01).2
      rw [e0, e1] at y
      rw [x, y, eimg]
    exact ⟨hv, ⟨z0, hUg₂ hzl, hW⟩, hw1, hprec, hbr, htr⟩
  · -- the lens between the second line and the next copy of the first
    intro hl
    have hbc : Below b₁.pos c.pos := ⟨t₁'.bc.1, t₁'.bc.2.1⟩
    obtain ⟨s₀, s₁, t₀, t₁, m, me, mx, mr⟩ := cell_of t₁'.hb hc hbc hl
    obtain ⟨hv, ⟨z₁, hz₁, hU⟩, hw1, hw2, hbr, hbl'⟩ := hl
    set U := points l.dom with hUdef
    have hUpc : IsPreconnected U := hU ▸ isPreconnected_connectedComponentIn
    have hUg : U ⊆ b₁.gapRegion c := hU ▸ connectedComponentIn_subset _ _
    have hUc : U ⊆ Gap a.pos c.pos := fun z hzU => ⟨t₁'.ab.2.1 (hUg hzU).1, (hUg hzU).2⟩
    have hUV := exterior U hUpc hzl hUc
    have hbcl : ∀ v ∈ Ioo s₀ s₁, v ∈ Ioo (0 : ℝ) 1 → b₁.pos (lt v) ∈ closure U :=
      fun v hv' hv01 => wall_closure t₁'.hb hc m mr hv01
        (Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hv')))
    have hβ := after U hUc hUV s₀ s₁ m.s0 m.slt m.s1 hbcl
    obtain ⟨r₀', r₁', r0I, r1I, r01, e0, e1, eimg⟩ := carry s₀ s₁ hβ m.slt m.s1
    have hUb₂ : U ⊆ (range b₂.pos)ᶜ := fun z hzU hzb => by
      have h1 : z ∈ (range b₁.pos)ᶜ := by
        rw [← t₁'.hb.sides.2.2.2.1]; exact Or.inl (hUg hzU).1
      exact h1 (cross₂ z hzb (hUV z hzU))
    have hUup : U ⊆ upSet b₂.pos := by
      have h1 : U ⊆ upSet b₂.pos ∪ downSet b₂.pos := by
        rw [t₂'.hb.sides.2.2.2.1]; exact hUb₂
      rcases hUpc.subset_or_subset t₂'.hb.sides.1 t₂'.hb.sides.2.1 t₂'.hb.sides.2.2.1 h1 with
        h | h
      · exact h
      · exfalso
        obtain ⟨σ₁, σ₂, hσ, hin⟩ := lt_interval m.t0 m.tlt m.t1
        refine t₂'.nbc (shared_of t₂'.hb hc t₂'.bI t₂'.cI hσ fun σ hσm => ?_).2
        obtain ⟨v, hv', hv01, hvσ⟩ := hin σ hσm
        have h2 : c.pos σ ∈ closure U := hvσ ▸ wall_closure t₁'.hb hc m mr hv01
          (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hv')))
        exact closure_both t₂'.hb (t₂'.bc.2.2.2 (mem_range_self σ)) (closure_mono h h2)
    have hUg₂ : U ⊆ b₂.gapRegion c := fun z hzU => ⟨hUup hzU, (hUg hzU).2⟩
    have hW : U = connectedComponentIn (b₂.gapRegion c) z0 := by
      refine Subset.antisymm (hUpc.subset_connectedComponentIn hzl hUg₂) ?_
      set W := connectedComponentIn (b₂.gapRegion c) z0 with hWdef
      have hUW : U ⊆ W := hUpc.subset_connectedComponentIn hzl hUg₂
      have hWg : W ⊆ b₂.gapRegion c := connectedComponentIn_subset _ _
      have hWpc : IsPreconnected W := isPreconnected_connectedComponentIn
      have hWc : W ⊆ Gap a.pos c.pos := fun z hzW => ⟨t₂'.ab.2.1 (hWg hzW).1, (hWg hzW).2⟩
      have hWV := exterior W hWpc (hUW hzl) hWc
      have hWb₁ : W ⊆ upSet b₁.pos ∪ downSet b₁.pos := by
        rw [t₁'.hb.sides.2.2.2.1]
        intro z hzW hzb
        have h1 : z ∈ (range b₂.pos)ᶜ := by
          rw [← t₂'.hb.sides.2.2.2.1]; exact Or.inl (hWg hzW).1
        exact h1 (cross₁ z hzb (hWV z hzW))
      have hWup : W ⊆ upSet b₁.pos := by
        rcases hWpc.subset_or_subset t₁'.hb.sides.1 t₁'.hb.sides.2.1 t₁'.hb.sides.2.2.1 hWb₁ with
          h | h
        · exact h
        · exact absurd (h (hUW hzl)) (disjoint_left.1 t₁'.hb.sides.2.2.1 (hUg hzl).1)
      have hWg₁ : W ⊆ b₁.gapRegion c := fun z hzW => ⟨hWup hzW, (hWg hzW).2⟩
      have h1 := hWpc.subset_connectedComponentIn (hUW hzl) hWg₁
      have h2 : connectedComponentIn (b₁.gapRegion c) z0 = U := by
        rw [hU] at hzl
        rw [hU, ← connectedComponentIn_eq hzl]
      rwa [h2] at h1
    have hprec : b₂.packedLine.precedes l.entry l.exit := by
      rw [me, mx, ← e0, ← e1]
      exact (precedes_iff t₂'.hb r0I r1I).2 r01.le
    have htr : (b₂.packedLine.between l.entry l.exit).openTrace = bank l.chart .right := by
      rw [← hbr, me, mx]
      have x := (between_eq t₁'.hb m.s0I m.s1I m.slt).2
      have y := (between_eq t₂'.hb r0I r1I r01).2
      rw [e0, e1] at y
      rw [x, y, eimg]
    exact ⟨hv, ⟨z0, hUg₂ hzl, hW⟩, hprec, hw2, htr, hbl'⟩

end W78.Same
