import IGBlueprint.Lib.N11_4SdoChr
import IGBlueprint.Lib.N5_4FinTrace
import IGBlueprint.Lib.N11_4RokTip

/-! # Node 11.4, the end of a side: the readings after the gate, for one stroke

A pass along the wall `W` on the side `s`, in a chart `φ`, stands at the cursor `c`; `d` is the domain after the part `z` of the next stroke (`Cuw`).
`rd_opp`, `rd_own`, `rd_wall`: at a point of the line off the path the word of `d` reads `avoid k` on the other side and `W - 2` on the side of the wall.
`rd_path`: where the line runs along the path, off the points where the wall counts, it reads nothing.
`beyond_off`: strictly beyond the base the line has left the arc. `push_seg`, `push_chart`: what holds along the line near a point holds near its image. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture IGBlueprint.Lib.N16_1Fin
open InteractingSLE.MartChar.RealFlow (rightImg)

variable {a : Stage} {t : ℝ≥0}

/-! ### The arc -/

/-- Strictly beyond the base the line is on the open ray and off the arc. -/
theorem beyond_off (hc : a ∈ GoodSt) (ht : 0 < t) (s : Side) (v : ℝ)
    (hv : rightImg (fun r => s.sign * a.toDrive.realDriver r) 0 t - s.sign * a.toDrive.realDriver t < s.sign * v) :
    segChart (a.segment t) (realPt v) ∉ (a.segment t).trace := by
  have hW := realDriver_cont hc.2.2.1.1
  have hW0 := realDriver_zero' hc.2.2.2
  have ht0 := NNReal.coe_nonneg t
  have hsq := N7_3Fin.sign_sq s
  obtain ⟨x, hx, hal, he⟩ := N11_4GateGeom.exists_alive_eq (V := fun r => s.sign * a.toDrive.realDriver r) (continuous_const.mul hW)
    (by simp [hW0]) ht0 (g := s.sign * v + s.sign * a.toDrive.realDriver t) (by linarith)
  obtain ⟨u, hu, hut⟩ := InteractingSLE.Restart.FCAux79.exists_isForwardSol_of_alive
    (w := fun r => s.sign * a.toDrive.realDriver r) (continuous_const.mul hW) (by simp [hW0]) ht0 hal
  have hut' : u t = ((s.sign * v : ℝ) : ℂ) := by
    rw [hut, he]; congr 1; ring
  have sol : QuantumZipper.IsForwardSol a.toDrive.realDriver ((s.sign * x : ℝ) : ℂ) t (fun r => (s.sign : ℂ) * u r) := by
    cases s
    · have h9 := InteractingSLE.Certify2426.isForwardSol_neg hu
      simpa [Side.sign, Side.select, neg_mul, one_mul] using h9
    · simpa [Side.sign, Side.select] using hu
  have e := N11_4GateGeom.chart_of_sol hc ht sol (v := v) (by
    show (s.sign : ℂ) * u t = v
    rw [hut']
    push_cast
    rw [← mul_assoc, ← Complex.ofReal_mul, hsq, Complex.ofReal_one, one_mul])
  rw [e, N4_6PrefixGeom.trace_segment_generated hc.1 t]
  rintro ⟨_, ⟨r, hr, rfl⟩, h⟩
  have hl : (r : ℝ≥0∞) < a.life := by rw [hc.2.1]; exact ENNReal.coe_lt_top
  exact N5_4Fin.eta_ne_of_alive hc.1 hc.2.2.1.1 hc.2.2.2 hl
    (N5_4Fin.Alive.mono (T := t) ⟨_, sol⟩ r.coe_nonneg (NNReal.coe_le_coe.2 hr.2)) (OnePoint.coe_injective h)

/-- What holds along the line near `v` holds near the image of `v`. -/
theorem push_seg (hc : a ∈ GoodSt) (ht : 0 < t) {v x₀ : ℝ} (hv : segChart (a.segment t) (realPt v) ∉ (a.segment t).trace)
    (e : segChart (a.segment t) (realPt v) = realPt x₀) {Q : Sph → Prop} (h : ∀ᶠ u : ℝ in 𝓝 v, Q (segChart (a.segment t) (realPt u))) :
    ∀ᶠ x : ℝ in 𝓝 x₀, Q (realPt x) := by
  set ψ := segChart (a.segment t)
  have c1 : Continuous fun u : ℝ => ψ (realPt u) := by
    simp_rw [ψ, seg_real hc ht]; exact OnePoint.continuous_coe.comp (continuous_bext hc)
  have c2 : Continuous fun u : ℝ => (bext a t u).re := Complex.continuous_re.comp (continuous_bext hc)
  have hr : ∀ u y : ℝ, ψ (realPt u) = realPt y → (bext a t u).re = y := fun u y h => by
    have h := (seg_real hc ht u).symm.trans h
    rw [show bext a t u = (y : ℂ) from OnePoint.coe_injective h, Complex.ofReal_re]
  have hO : ∀ᶠ u : ℝ in 𝓝 v, ψ (realPt u) ∉ (a.segment t).trace := c1.continuousAt.eventually ((N9_8.isClosed_trace _).isOpen_compl.mem_nhds hv)
  have hi : InjOn (fun u : ℝ => (bext a t u).re) {u | ψ (realPt u) ∉ (a.segment t).trace} := fun u hu u' hu' huu => by
    obtain ⟨y, e1, h1⟩ := N11_4GateGeom.bank_side hc ht u hu
    obtain ⟨y', e2, h2⟩ := N11_4GateGeom.bank_side hc ht u' hu'
    have : y = y' := (hr _ _ e1).symm.trans (huu.trans (hr _ _ e2))
    subst this
    rcases h1 with ⟨p1, -, -, h1⟩ | ⟨p1, -, -, h1⟩ <;> rcases h2 with ⟨p2, -, -, h2⟩ | ⟨p2, -, -, h2⟩
    · rw [h1, h2]
    · linarith
    · linarith
    · rw [h1, h2]
  have key := nhds_le_map c2 hO hi
  rw [hr _ _ e] at key
  refine key ?_
  show ∀ᶠ u : ℝ in 𝓝 v, Q (realPt (bext a t u).re)
  filter_upwards [h, hO] with u h1 h2
  obtain ⟨y, e1, -⟩ := N11_4GateGeom.bank_side hc ht u h2
  rw [hr _ _ e1, ← e1]; exact h1

/-! ### The cursor -/

variable {k : ℝ} {s : Side} {W : Wall} {h : HField} {c : Cursor} {φ : SphereMap}

theorem push_chart (S : St k s W h c) {x₀ q : ℝ} (hx : x₀ ∈ s.ray) (e : c.chart (realPt x₀) = realPt q) {Q : Sph → Prop}
    (h : ∀ᶠ x : ℝ in 𝓝 x₀, Q (c.chart (realPt x))) : ∀ᶠ y : ℝ in 𝓝 q, Q (realPt y) := by
  have E := S.trav.emb
  have hr : ∀ᶠ x : ℝ in 𝓝 x₀, x ∈ s.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
  have hy : ∀ x ∈ s.ray, c.chart (realPt x) = realPt (value (c.chart (realPt x))).re := fun x hx => by
    obtain ⟨y, -, e⟩ := trav_ray S.trav hx
    rw [Emb.re_eq e.symm]; exact e.symm
  have key := nhds_le_map E.continuous_re hr (fun x hx x' hx' hh => by
    refine realPt_inj (E.inj (realPt_mem x) (realPt_mem x') ?_)
    rw [hy x hx, hy x' hx']; exact congrArg realPt hh)
  rw [Emb.re_eq e] at key
  refine key ?_
  show ∀ᶠ x : ℝ in 𝓝 x₀, Q (realPt (value (c.chart (realPt x))).re)
  filter_upwards [h, hr] with x h1 h2
  rw [← hy x h2]; exact h1

/-- The reading on the side of the wall, from the wall beside the image. -/
theorem st_own (hk : 0 < k) (S : St k s W h c) {v q r : ℝ} (hv : v ∈ s.ray) (e : c.chart (realPt v) = realPt q)
    (H : ∀ᶠ y : ℝ in 𝓝 q, W.val |y| = r) : c.w.cum s |v| = r - 2 := by
  have hT := S.trav
  have hc : Continuous fun z : ℝ => (value (c.chart (realPt (s.sign * z)))).re := hT.emb.continuous_re.comp (continuous_const.mul continuous_id)
  have h0 : (value (c.chart (realPt (s.sign * |v|)))).re = q := by rw [← (ray_eq hv).1]; exact Emb.re_eq e
  refine st_value S s (abs_nonneg v) ?_ hk
  have hc0 := hc.tendsto |v|
  rw [h0] at hc0
  have hev : ∀ᶠ z in 𝓝[>] |v|, W.val |(value (c.chart (realPt (s.sign * z)))).re| = r := (hc0.eventually H).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with z hz (hzv : |v| < z)
  have hzs : s.sign * z ∈ s.ray := (ray_sign ((abs_nonneg v).trans_lt hzv)).1
  have hn0 : ∀ᶠ x : ℝ in 𝓝 (s.sign * z), x ∈ s.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hzs
  have hn : near s c.chart (s.sign * z) := hn0.mono fun x hx => trav_ray hT hx
  have hopp : c.chart (realPt (s.sign * z)) ∉ s.opp.physicalRay := by
    obtain ⟨y, hy, e⟩ := trav_ray hT hzs
    have hy : 0 < s.sign * y := hy
    rw [← e, mem_opp]; exact not_lt.2 hy.le
  refine ⟨fun h => absurd h hopp, fun _ => ?_⟩
  have : seen s W c.chart (s.sign * z) = r := by unfold seen; rw [ite_eq_left hn]; exact hz
  rw [this]; ring

/-- Where the pass has drawn there is no reading off the wall. -/
theorem st_path (hk : 0 < k) (S : St k s W h c) {v : ℝ} (hv : v ∈ s.opp.ray) (hP : ∀ᶠ x : ℝ in 𝓝 v, c.chart (realPt x) ∈ c.past.trace)
    (H : ∀ᶠ x : ℝ in 𝓝 v, ∀ y ∈ s.ray, c.chart (realPt x) = realPt y → W.val |y| = 0) : c.w.cum s.opp |v| = 0 := by
  have hT := S.trav
  refine st_value S s.opp (abs_nonneg v) ?_ hk
  have hc : Tendsto (fun z : ℝ => s.opp.sign * z) (𝓝 |v|) (𝓝 v) := by
    have : Tendsto (fun z : ℝ => s.opp.sign * z) (𝓝 |v|) (𝓝 (s.opp.sign * |v|)) := (continuous_const.mul continuous_id).continuousAt
    rwa [← (ray_eq hv).1] at this
  have hev := (hc.eventually (hP.and H)).filter_mono (nhdsWithin_le_nhds (s := Ioi |v|))
  filter_upwards [hev] with z hz
  refine ⟨fun h => (disjoint_left.1 hT.walk.off hz.1 h).elim, fun _ => ?_⟩
  have : seen s W c.chart (s.opp.sign * z) = 0 := by
    unfold seen
    split_ifs with hn
    · obtain ⟨y, hy, e⟩ : c.chart (realPt (s.opp.sign * z)) ∈ s.physicalRay := hn.self_of_nhds
      rw [Emb.re_eq e.symm]; exact hz.2 y hy e.symm
    · rfl
  rw [this, sign_opp]; ring

/-! ### The domain after the gate -/

variable {z : Curve} {d : ChordData}

/-- The readings along the line of `d`, for the stroke of one pass. -/
structure Stk (k : ℝ) (s : Side) (W : Wall) (h : HField) (c : Cursor) (φ : SphereMap) (z : Curve) (d : ChordData) (a : Stage) (t : ℝ≥0) : Prop where
  pos : 0 < k
  st : St k s W h c
  cont : ContinuousOn φ (closure half)
  inj : InjOn φ (closure half)
  cut : Cuw (tidyData φ c) z d a t

theorem Stk.tr (K : Stk k s W h c φ z d a t) : (strokePath φ c).trace = φ '' c.past.trace := (map_facts K.st.trav.walk.sub K.cont).2.2

/-- A point of the line off the arc, read at the cursor. -/
theorem Stk.old (K : Stk k s W h c φ z d a t) {τ : Side} {v : ℝ} (hv : v ∈ τ.ray) (hz : d.f (realPt v) ∉ z.trace) :
    ∃ x₀ ∈ τ.ray, d.f (realPt v) = φ (c.chart (realPt x₀)) ∧ d.w.cum τ |v| = c.w.cum τ |x₀| ∧
      ∀ Q : Sph → Prop, (∀ᶠ u : ℝ in 𝓝 v, Q (d.f (realPt u))) → ∀ᶠ x : ℝ in 𝓝 x₀, Q (φ (c.chart (realPt x))) := by
  have C := K.cut
  have hp : segChart (a.segment t) (realPt v) ∉ (a.segment t).trace := fun hc => hz (by rw [C.tr, C.df]; exact mem_image_of_mem _ hc)
  obtain ⟨x₀, hx₀, e1, e2, e3⟩ := C.old (tidy_ordered K.st.ord) hv hz
  refine ⟨x₀, hx₀, e2, e3.trans (tidy_cum K.st.ord τ _), fun Q hQ => ?_⟩
  refine push_seg C.stage C.pos hp e1 (Q := fun p => Q (φ (c.chart p))) ?_
  exact hQ.mono fun u hu => by rw [C.df] at hu; exact hu

theorem Stk.rd_opp (K : Stk k s W h c φ z d a t) {v : ℝ} (hv : v ∈ s.opp.ray) (hz : d.f (realPt v) ∉ z.trace)
    (hP : d.f (realPt v) ∉ (strokePath φ c).trace) : d.w.cum s.opp |v| = avoid k := by
  obtain ⟨x₀, hx₀, e1, e2, -⟩ := K.old hv hz
  rw [e2]
  refine st_reading_opp K.pos K.st hx₀ ?_
  have h1 : c.chart (realPt x₀) ∈ s.opp.physicalRay ∪ c.past.trace := by
    rw [← K.st.trav.left]
    refine mem_image_of_mem _ ⟨x₀, ?_, rfl⟩
    have : 0 < s.opp.sign * x₀ := hx₀
    rw [sign_opp] at this
    show s.sign * x₀ ≤ 0
    linarith
  refine h1.resolve_right fun h2 => hP ?_
  rw [K.tr, e1]; exact mem_image_of_mem _ h2

theorem Stk.rd_wall (K : Stk k s W h c φ z d a t) {v r : ℝ} (hv : v ∈ s.ray) (hz : d.f (realPt v) ∉ z.trace) {Q : Sph → Prop}
    (hQ : ∀ᶠ u : ℝ in 𝓝 v, Q (d.f (realPt u))) (H : ∀ y ∈ s.ray, (∀ᶠ y' : ℝ in 𝓝 y, Q (φ (realPt y'))) → W.val |y| = r) :
    d.w.cum s |v| = r - 2 := by
  obtain ⟨x₀, hx₀, e1, e2, hp⟩ := K.old hv hz
  rw [e2]
  obtain ⟨q, hq, e⟩ := trav_ray K.st.trav hx₀
  refine st_own K.pos K.st hx₀ e.symm ?_
  have h1 := push_chart K.st hx₀ e.symm (Q := fun p => Q (φ p)) (hp Q hQ)
  have h2 : ∀ᶠ y : ℝ in 𝓝 q, y ∈ s.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hq
  filter_upwards [h1.eventually_nhds, h2] with y h3 h4 using H y h4 h3

theorem Stk.rd_path (K : Stk k s W h c φ z d a t) {τ : Side} {v : ℝ} (hv : v ∈ τ.ray) {N : Set Sph}
    (hP : ∀ᶠ u : ℝ in 𝓝 v, d.f (realPt u) ∈ (strokePath φ c).trace ∪ z.trace) (hN : ∀ᶠ u : ℝ in 𝓝 v, d.f (realPt u) ∈ N)
    (H : ∀ y ∈ s.ray, φ (realPt y) ∈ N → W.val |y| = 0) : d.w.cum τ |v| = 0 := by
  have C := K.cut
  have hT := K.st.trav
  have ho := tidy_ordered K.st.ord
  have hv0 := (ray_eq hv).2
  have hc : Tendsto (fun r : ℝ => τ.sign * r) (𝓝 |v|) (𝓝 v) := by
    have : Tendsto (fun r : ℝ => τ.sign * r) (𝓝 |v|) (𝓝 (τ.sign * |v|)) := (continuous_const.mul continuous_id).continuousAt
    rwa [← (ray_eq hv).1] at this
  have hev : ∀ᶠ r in 𝓝[>] |v|, d.w.cum τ r = d.w.cum τ |v| ∧ (d.f (realPt (τ.sign * r)) ∈ (strokePath φ c).trace ∪ z.trace ∧ d.f (realPt (τ.sign * r)) ∈ N) :=
    (N11_4Rok.cum_right d.w τ |v|).and ((hc.eventually (hP.and hN)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hb : |v| < b := hb
  -- two points of the interval
  set r₁ := (|v| + b) / 2 with h1
  set r₂ := (|v| + r₁) / 2 with h2
  have i1 : r₁ ∈ Ioo |v| b := ⟨by linarith, by linarith⟩
  have i2 : r₂ ∈ Ioo |v| b := ⟨by linarith, by linarith⟩
  have p1 := ray_sign (s := τ) (hv0.trans i1.1)
  have p2 := ray_sign (s := τ) (hv0.trans i2.1)
  by_cases hn : rightImg (fun r => τ.sign * a.toDrive.realDriver r) 0 t - τ.sign * a.toDrive.realDriver t ≤ τ.sign * (τ.sign * r₂)
  swap
  · have := N11_4Rok.cum_below ho C.stage C.word τ p2.1 hn
    rw [p2.2] at this
    rw [← (hI i2).1, C.dw]; exact this
  have hlt : τ.sign * (τ.sign * r₂) < τ.sign * (τ.sign * r₁) := by
    rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul, one_mul]; linarith
  have hoff := beyond_off C.stage C.pos τ (τ.sign * r₁) (hn.trans_lt hlt)
  have ginj : InjOn (tidyData φ c).f (closure half) := K.inj.comp hT.emb.inj hT.emb.maps
  obtain ⟨y₀, e0, -⟩ := N11_4GateGeom.bank_side C.stage C.pos _ hoff
  have hz1 : d.f (realPt (τ.sign * r₁)) ∉ z.trace := by
    rw [C.tr, C.df]
    rintro ⟨p, hp, e⟩
    have := ginj (C.sub hp) (by rw [e0]; exact realPt_mem _) e
    exact hoff (this ▸ hp)
  have hzc : ∀ᶠ u : ℝ in 𝓝 (τ.sign * r₁), d.f (realPt u) ∉ z.trace ∧ d.f (realPt u) ∈ (strokePath φ c).trace ∪ z.trace ∧ d.f (realPt u) ∈ N := by
    have c1 : Continuous fun u : ℝ => d.f (realPt u) := by
      have c2 : Continuous fun u : ℝ => segChart (a.segment t) (realPt u) := by
        simp_rw [seg_real C.stage C.pos]; exact OnePoint.continuous_coe.comp (continuous_bext C.stage)
      have c3 : ContinuousOn (tidyData φ c).f (closure half) := K.cont.comp hT.emb.cont hT.emb.maps
      obtain ⟨U, -, hU2⟩ := segChart_chord C.stage C.pos
      have mp : ∀ u : ℝ, segChart (a.segment t) (realPt u) ∈ closure half := fun u => by
        by_cases h : segChart (a.segment t) (realPt u) ∈ (a.segment t).trace
        · exact C.sub h
        · obtain ⟨y, e, -⟩ := N11_4GateGeom.bank_side C.stage C.pos u h
          rw [e]; exact realPt_mem _
      simp_rw [C.df]
      exact c3.comp_continuous c2 mp
    refine (c1.continuousAt.eventually ((N9_8.isClosed_trace _).isOpen_compl.mem_nhds hz1)).and ?_
    have hcr : Tendsto (fun u : ℝ => τ.sign * u) (𝓝 (τ.sign * r₁)) (𝓝 r₁) := by
      have : Tendsto (fun u : ℝ => τ.sign * u) (𝓝 (τ.sign * r₁)) (𝓝 (τ.sign * (τ.sign * r₁))) := (continuous_const.mul continuous_id).continuousAt
      rwa [← mul_assoc, sign_sq, one_mul] at this
    filter_upwards [hcr.eventually (Ioo_mem_nhds i1.1 i1.2)] with u hu
    have := (hI hu).2
    rwa [← mul_assoc, sign_sq, one_mul] at this
  obtain ⟨x₀, hx₀, e1, e2, hp⟩ := K.old p1.1 hz1
  rw [p1.2, (hI i1).1] at e2
  rw [e2]
  have hpast : ∀ᶠ x : ℝ in 𝓝 x₀, c.chart (realPt x) ∈ c.past.trace ∧ φ (c.chart (realPt x)) ∈ N := by
    filter_upwards [hp (fun p => p ∉ z.trace ∧ p ∈ (strokePath φ c).trace ∪ z.trace ∧ p ∈ N) hzc] with x hx
    refine ⟨?_, hx.2.2⟩
    have h3 := hx.2.1.resolve_right hx.1
    rw [K.tr] at h3
    obtain ⟨p, hp, e⟩ := h3
    exact K.inj (hT.walk.sub hp) (hT.emb.maps (realPt_mem x)) e ▸ hp
  by_cases hs : τ = s
  · subst hs
    obtain ⟨g, hg, -⟩ := hT.real
    have hx' : 0 < τ.sign * x₀ := hx₀
    have h4 := hpast.self_of_nhds.1
    rw [hg x₀ hx'.le] at h4
    obtain ⟨x, hx, e⟩ := hT.of_trace (realPt_mem x₀) (by rw [hg x₀ hx'.le]; exact h4)
    rw [realPt_inj e] at hx
    exact absurd hx' (not_lt.2 hx)
  · obtain rfl : τ = s.opp := by cases s <;> cases τ <;> first | rfl | exact absurd rfl hs
    refine st_path K.pos K.st hx₀ (hpast.mono fun x hx => hx.1) (hpast.mono fun x hx y hy e => H y hy ?_)
    rw [← e]; exact hx.2

end IGBlueprint.Lib.N11_4Sdo
