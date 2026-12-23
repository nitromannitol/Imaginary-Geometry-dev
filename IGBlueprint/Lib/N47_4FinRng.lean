import IGBlueprint.Lib.N47_4FinTls

/-!
# Node 47.4: the strict programs from the target fill the radial path

`Site`: what holds for one field. `trace_eq`: the closed union of the reached programs is the trace of the radial path. A program stays on the
path since its late comparison paths do. Conversely the ray of the angle `3` hits rational balls as close to the target as we like; the path up to
such a hit is a chord of a comparison slit, where the programs which start with this angle and this ball are dense.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_3Fin (cut_common run_part_one run_part_zero trace_part trace_zero_part image_glue Continues)

local notation "𝕀" => unitInterval

/-! ### The radial path -/

section Path

variable {r : Radial}

theorem path_ne_zero (h : Whole r) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : r.path.run s ≠ pt 0 := by
  have hc := h.cont_path
  have h0 : ∀ x ∈ 𝕀, x < 1 → N47_2Fin.pathF r x ≠ pt 0 := fun x _ hx e => by
    unfold N47_2Fin.pathF at e
    rw [ite_eq_left hx] at e
    have h1 := (h.zero_mem (x/(1-x)).toNNReal).2
    refine h1 ?_
    have h2 : pt (r.tip (x/(1-x)).toNNReal) ∈ (r.arc (x/(1-x)).toNNReal).trace := by
      rw [← h.arc_finish]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
    rw [h.arc_trace] at h2
    obtain ⟨z, hz, h3⟩ := h2
    rw [e] at h3
    rwa [← OnePoint.coe_injective h3]
  have hne : ∃ x ∈ 𝕀, ∃ y ∈ 𝕀, N47_2Fin.pathF r x ≠ N47_2Fin.pathF r y :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, fun e => h0 0 ⟨le_rfl, zero_le_one⟩ zero_lt_one (by
      rw [e]; unfold N47_2Fin.pathF; rw [ite_eq_right (lt_irrefl _)])⟩
  obtain ⟨φ, hφ⟩ := exists_clock hc hne
  rw [← N47_2Fin.path_def] at hφ
  obtain ⟨x, hx, e⟩ := hφ.surj ⟨hs.1, hs.2.le⟩
  have hx1 : x < 1 := hx.2.lt_of_ne fun h1 => hs.2.ne (by rw [← e, h1, hφ.one])
  rw [← e, hφ.run x hx]
  exact h0 x hx hx1

theorem path_finish (h : Whole r) : r.path.finish = pt 0 := by
  let p : RawCurve := ⟨fun x => N47_2Fin.pathF r x, h.cont_path.domRestrict⟩
  have hp : r.path = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [hp, N4_3Rep.finish_ofRaw]
  show N47_2Fin.pathF r ((1 : unitInterval) : ℝ) = _
  unfold N47_2Fin.pathF; simp

theorem arc_sub (h : Whole r) (v : ℝ≥0) : (r.arc v).trace ⊆ r.path.trace := by
  obtain ⟨τ, hτ, e⟩ := h.arc_path v
  rw [e, trace_part _ le_rfl hτ.1 hτ.2]
  exact image_mono (Icc_subset_Icc_right hτ.2)

theorem isClosed_trace (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

/-- A point of the path before the target comes before every late point. -/
theorem exists_late_nhd (h : Whole r) {x : Sph} (hx : x ∈ r.path.trace) (h0 : x ≠ pt 0) :
    ∃ V ∈ 𝓝 (pt 0), ∀ z ∈ V, z ∈ r.path.trace → x ∈ (r.path.through {z}).trace := by
  obtain ⟨s, hs, rfl⟩ := hx
  have hs1 : s < 1 := hs.2.lt_of_ne fun e => h0 (by rw [e]; exact path_finish h)
  refine ⟨(r.path.run '' Icc 0 s)ᶜ, (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed.isOpen_compl.mem_nhds ?_, fun z hz hzt => ?_⟩
  · rintro ⟨t, ht, e⟩; exact path_ne_zero h ⟨ht.1, ht.2.trans_lt hs1⟩ e
  · obtain ⟨t, ht, e⟩ := hzt
    obtain ⟨h1, h2, -, -⟩ := run_firstTime_mem (Y := r.path) isClosed_singleton ht (mem_singleton_iff.2 e)
    have h3 : s < r.path.firstTime {z} := not_le.1 fun h4 => hz ⟨_, ⟨h2.1, h4⟩, mem_singleton_iff.1 h1⟩
    unfold Curve.through
    rw [trace_part _ le_rfl h2.1 h2.2]
    exact ⟨s, ⟨hs.1, h3.le⟩, rfl⟩

end Path

/-! ### One field -/

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {B : Set Candidate} {g : HField}

/-- The programs of the comparison: rational ones and the two extreme ones. -/
def pool (D : HitBook) : Set HitProgram := {p | p.avoids D (pt 0) ∧ (p.rational ∨ ∃ s, p = .extreme s)}

/-- What holds for almost every field: the radial path, the late candidates, the limits of the programs. -/
structure Site (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (B : Set Candidate) (g : HField) : Prop where
  whole : Whole (radialTarget K w u g)
  start : (radialPath K w u g).start = pt (cis (2*u.arg))
  late : ∀ V ∈ 𝓝 (pt 0), ∀ t : ℝ≥0, ∃ v > t, ∃ d ∈ B, represents d K w u g v ∧ d.tip K w u g ∈ V ∧ pt ((radialTarget K w u g).tip v) = d.tip K w u g
  comp : ∀ d ∈ B, d.available K w g → comparison d K w u g
  lim : ∀ p ∈ pool D, limitAlong p D K w u g B (fromCenter D K w u p g)
  ret : ∀ p ∈ pool D, ∀ d ∈ B, d.available K w g → N47_3Fin.retains p D K w u g d ∧ (p.strict → earlierTips p D K w u g d)

/-- What holds for almost every field: the strict programs at the candidates. -/
structure Dense (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (B : Set Candidate) (g : HField) : Prop where
  ins : ∀ p ∈ HitProgram.dictionary D, ∀ d ∈ B, d.available K w g → (p.path D K w u g d).trace ⊆ (cut d K w u g).trace
  dense : ∀ θ ∈ rationalAngles, ∀ i, pt 0 ∉ pt '' D.tests i → ∀ d ∈ B, d.available K w g →
    let b := (⟨[(θ,i)],none⟩ : HitProgram).outcome D K w u g d
    let F := d.chart K w u g
    b.insideTip → (∃ e, b.log.getLast? = some e ∧ e.used = true) → d.tip K w u g ∉ pt '' D.tests i →
      ((tipChord b K).map (F ∘ b.state.chart ∘ exchange)).trace ⊆
        closure (⋃ p ∈ {p ∈ HitProgram.dictionary D | p.tests.head? = some (θ,i)},
          ⋃ (_ : reached D (p.path D K w u g d) p.tests), (p.path D K w u g d).trace)
  head : ∀ p ∈ HitProgram.dictionary D, ∀ θ i, p.tests.head? = some (θ,i) → ∀ d ∈ B, d.available K w g →
    ((⟨[(θ,i)],none⟩ : HitProgram).path D K w u g d).Prefix (p.path D K w u g d)
  stop : ∀ θ ∈ rationalAngles, ∀ q, pt 0 ∉ pt '' D.tests (.inl q) → ∀ d ∈ B, d.available K w g → d.tip K w u g ∉ pt '' D.tests (.inl q) →
    (((⟨[],some θ⟩ : HitProgram).path D K w u g d).trace ∩ pt '' D.tests (.inl q)).Nonempty →
      let b := (⟨[(θ,.inl q)],none⟩ : HitProgram).outcome D K w u g d
      b.insideTip ∧ (∃ e, b.log.getLast? = some e ∧ e.used = true) ∧ d.chart K w u g b.state.past.finish ∈ pt '' D.tests (.inl q)
  cont : ∀ p ∈ HitProgram.dictionary D, ∀ d ∈ B, ∀ d' ∈ B, d.available K w g → d'.available K w g →
    Continues (p.aim D 0) disc (p.path D K w u g d) (p.path D K w u g d')

theorem pool_of_dictionary {p : HitProgram} (hp : p ∈ HitProgram.dictionary D) : p ∈ pool D := ⟨hp.2.2, Or.inl hp.1⟩

theorem strict_of_rational {p : HitProgram} (hp : p.rational) : p.strict := ⟨hp.1, fun θ h => (hp.2 θ h).1⟩

theorem disc_nhds0 : disc ∈ 𝓝 (pt 0) := N47_2Fin.isRegion_disc.1.mem_nhds ⟨0, by simp [IGBlueprint.D], rfl⟩

theorem three_mem : (3 : ℝ) ∈ rationalAngles :=
  ⟨⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_gt_three]⟩, ⟨3, by norm_num⟩⟩

theorem fin_ne (u : ℂ) : cpt (2*u.arg) ≠ pt 0 := fun h => by
  have h1 := OnePoint.coe_injective h
  have h2 := norm_cis (2*u.arg)
  rw [h1] at h2; simp at h2

/-- The path of a program with a last angle is simple. -/
theorem Site.simple (S : Site D K w u B g) {p : HitProgram} (hp : p ∈ pool D) {d : Candidate} (hd : d ∈ B) (ha : d.available K w g)
    (hn : (p.path D K w u g d).Nontrivial) : (p.path D K w u g d).Simple := (S.ret p hp d hd ha).1.2.1 hn

theorem exists_ball (D : HitBook) {z : ℂ} (hz : z ∈ IGBlueprint.D) {W : Set Sph} (hW : IsOpen W) (hzW : pt z ∈ W) :
    ∃ q, z ∈ D.tests (.inl q) ∧ pt '' D.tests (.inl q) ⊆ W := by
  have hz1 : ‖z‖ < 1 := by simpa [IGBlueprint.D] using hz
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (hW.preimage OnePoint.continuous_coe) z hzW
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (show (0 : ℝ) < min (ε / 4) ((1 - ‖z‖) / 4) from lt_min (by linarith) (by linarith))
  have hρ1 := hρ.trans_le (min_le_left _ _)
  have hρ2 := hρ.trans_le (min_le_right _ _)
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show z.re - ρ / 4 < z.re + ρ / 4 by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show z.im - ρ / 4 < z.im + ρ / 4 by linarith)
  set c : ℂ := (a : ℂ) + (b : ℂ) * Complex.I with hc
  have hdz : ‖z - c‖ ≤ ρ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h2 : (z - c).re = z.re - a := by simp [hc]
    have h3 : (z - c).im = z.im - b := by simp [hc]
    rw [h2, h3]
    have h4 : |z.re - a| ≤ ρ / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : |z.im - b| ≤ ρ / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hcz : ‖c‖ ≤ ‖z‖ + ρ := by
    have h2 := norm_sub_norm_le c z
    rw [norm_sub_rev] at h2; linarith
  have ht : D.tests (.inl (a,b,ρ)) = Metric.closedBall c ρ := by
    unfold HitBook.tests
    dsimp only
    rw [ite_eq_left]
    · exact ⟨by exact_mod_cast hρ0, by rw [← hc]; linarith⟩
  refine ⟨(a,b,ρ), ?_, ?_⟩
  · rw [ht, Metric.mem_closedBall, dist_eq_norm]; exact hdz
  · rw [ht]
    rintro _ ⟨y, hy, rfl⟩
    refine h1 ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - z‖ = ‖(y - c) - (z - c)‖ := by congr 1; ring
      _ ≤ ‖y - c‖ + ‖z - c‖ := norm_sub_le _ _
      _ < ε := by linarith

/-- A curve which agrees with a simple one after its beginning is not one point. -/
theorem nt_of_joined {A V : Set Sph} {X Y : Curve} (h : N47_3Fin.Joined A V X Y) (hX : X.Simple) : Y.Nontrivial := by
  obtain ⟨s, hs, t, ht, -, h2⟩ := h
  have h3 := part_nt hX hs.1.le hs.2 le_rfl
  rw [h2, Curve.Nontrivial, trace_part _ ht.1.le ht.2.le le_rfl] at h3
  exact h3.mono (image_mono (Icc_subset_Icc_left ht.1.le))

theorem mem_of_joined {A V : Set Sph} {X Y : Curve} (h : N47_3Fin.Joined A V X Y) {x : Sph} (hx : x ∈ X.trace) (hV : x ∉ V) : x ∈ Y.trace := by
  obtain ⟨s, hs, t, ht, h1, h2⟩ := h
  rw [trace_zero_part _ hs, trace_zero_part _ ht] at h1
  obtain ⟨a, ha, rfl⟩ := hx
  have h3 : s < a := not_le.1 fun e => hV (h1 (Or.inl ⟨a, ⟨ha.1, e⟩, rfl⟩)).1
  have h4 : X.run a ∈ (X.part s 1).trace := by rw [trace_part _ hs.1.le hs.2.le le_rfl]; exact ⟨a, ⟨h3.le, ha.2⟩, rfl⟩
  rw [h2, trace_part _ ht.1.le ht.2.le le_rfl] at h4
  exact image_mono (Icc_subset_Icc_left ht.1.le) h4

theorem Site.joined (S : Site D K w u B g) {p : HitProgram} (hp : p ∈ pool D) {V : Set Sph} (hV : V ∈ 𝓝 (pt 0)) :
    ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N → N47_3Fin.Joined (p.aim D 0) V (fromCenter D K w u p g) (p.path D K w u g d) :=
  (S.lim p hp).2.2.2.2.2 V hV

theorem Site.sub (S : Site D K w u B g) {d : Candidate} {v : ℝ≥0} (h : represents d K w u g v) :
    (cut d K w u g).trace ⊆ (radialPath K w u g).trace := by
  rw [← h.2]; exact arc_sub S.whole v

/-- **The strict programs stay on the radial path.** -/
theorem Site.path_sub (S : Site D K w u B g) (E : Dense D K w u B g) {p : HitProgram} (hp : p ∈ HitProgram.dictionary D) :
    (fromCenter D K w u p g).trace ⊆ (radialPath K w u g).trace := by
  have hl := S.lim p (pool_of_dictionary hp)
  intro x hx
  by_cases h0 : x = pt 0
  · rw [h0, ← path_finish S.whole]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  obtain ⟨N, hN, h1⟩ := S.joined (pool_of_dictionary hp) (isOpen_compl_singleton.mem_nhds (Ne.symm h0) : ({x}ᶜ : Set Sph) ∈ 𝓝 (pt 0))
  obtain ⟨v, -, d, hd, hr, hdN, -⟩ := S.late N hN 0
  exact S.sub hr (E.ins p hp d hd hr.1 (mem_of_joined (h1 d hd hr.1 hdN) hx fun h => h rfl))

end IGBlueprint.Lib.N47_4Fin
