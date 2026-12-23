import IGBlueprint.Lib.N79_1FedTsdSid
import IGBlueprint.Lib.N79_1TrwTrn

/-!
# `JoinRootAt` of node 79.1: the side of the start of the line of the edge, for either line

`edge_closedS`, `edge_sideS`, `sided_refS`: `N79_1FedSrp.edge_closed`, `N79_1FedTsd.edge_side`, `N79_1FedTsd.sided_ref` for the line `j`. Same proofs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1Jrw

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedTsd IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Trw
open IGBlueprint.Lib.N79_1RulOrd (Graph full)
open IGBlueprint.Lib.N79_1RulCal (Hold Edged Held exists_runs runs_turn runs_hold argOf_quarter pnt)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N66_1Fin (Sided)
open IGBlueprint.Lib.N79_1Edge (rot rot_simple)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf edgeLine_rot)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {j : Bool}

/-- The line of the edge is a simple curve in the closed right half-plane. -/
theorem edge_closedS {c ε y : ℝ} {h : Fld I.window} (H : InHalf c ε y (lineIn p I j c ε y (I.edgeField p h c ε))) :
    (I.edgeLine p j c ε y h).Simple ∧ ∀ s ∈ Icc (0:ℝ) 1, (I.edgeLine p j c ε y h).run s = pt (value ((I.edgeLine p j c ε y h).run s)) ∧
      0 ≤ (value ((I.edgeLine p j c ε y h).run s)).re := by
  rw [edgeLine_rot H]
  refine ⟨rot_simple H.simple, fun s hs => ?_⟩
  set C := lineIn p I j c ε y (I.edgeField p h c ε) with hC
  obtain ⟨φ, -, hφ, -, -, hr⟩ := N79_1Edge.exists_rot_clock H.simple
  obtain ⟨u, hu⟩ := hφ ⟨s, hs⟩
  have h1 := hr u
  have hux : ((φ u : unitInterval) : ℝ) = s := congrArg Subtype.val hu
  rw [hux] at h1
  have hm : C.run u ∈ C.trace := ⟨u, u.2, rfl⟩
  obtain ⟨z, e, hz⟩ := N79_1Clo.half_mem (H.half hm) (N79_1Clo.half_ne (H.near hm))
  rw [h1, e, N79_1Edge.rot_pt]
  refine ⟨rfl, ?_⟩
  show 0 ≤ (-Complex.I * z).re
  simpa using hz

/-- **The path has side charts at its times in the strip.** -/
theorem sided_refS (s : Bool) (hDF : DiskRefAt s) : InRefsAt s fun p I _ _ A => ∀ u ∈ Ioo (0:ℝ) 1, A.run u ∈ I.strip → Sided univ (full p s 0 A) u := by
  intro p I hp hI hs ht x hx L hL
  have hx' : mid I x ∈ Ioo 0 I.modulus := mid_mem hx
  have r1 : ∀ᵐ φ ∂refLaw p I, ∀ (c z : ℚ × ℚ) (δ η ε : ℚ), pnt z ∈ ball (pnt c) (δ:ℝ) → (δ:ℝ) < η → (η:ℝ) < ε → 2 * (ε:ℝ) < π →
      ball (pnt c) (ε:ℝ) ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) φ →
      ∀ (M : ℝ) (W : ℂ) (A : Curve), Graph M A W → A.Simple → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
        (A.part a b).subarc (I.localRay p s (win (ball (pnt c) δ)) (win (ball (pnt c) η)) (win (ball (pnt c) ε)) (pnt z) h) →
          ∀ t ∈ Ioo a b, ∃ m : ℤ, ∀ᶠ u in 𝓝 t, Hold p I s A h u m ∧ Sided univ (full p s 0 A) u := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun z => ae_all_iff.2 fun δ => ae_all_iff.2 fun η => ae_all_iff.2 fun ε => ?_
    by_cases hc : pnt z ∈ ball (pnt c) (δ:ℝ) ∧ (δ:ℝ) < η ∧ (η:ℝ) < ε ∧ 2 * (ε:ℝ) < π ∧ ball (pnt c) (ε:ℝ) ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)}
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      filter_upwards [ae_holdS (s := s) hp hI hs ht hx' h1 h2 h3 h4 h5] with φ hφ _ _ _ _ _ using hφ
    · exact .of_forall fun φ h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ hc
  filter_upwards [ae_disk hp hI hs ht hL s r1, follows_smallR s hDF p I hp hI hs ht x hx L hL] with y k1 k3 A hA h hh t ht' hst
  have gr := line_graphS hx.1 hA
  obtain ⟨c, z, δ, η, ε, a, b, ⟨x1, x2, rfl⟩, ⟨y1, y2, rfl⟩, m1, m2, m3, m4, m5, -, m6, m7, m8, m9, m10⟩ := k3 A hA h hh t ht' hst univ isOpen_univ (by rw [← gr.pt_ext ⟨ht'.1.le, ht'.2.le⟩]; exact ⟨_, trivial, rfl⟩)
  obtain ⟨m, hm⟩ := k1 (x1, x2) (y1, y2) δ η ε m4 (by exact_mod_cast m1) (by exact_mod_cast m2) m3 (ball_subset_closedBall.trans m5) h hh x _ A gr hA.1 a b m6
    (m7.trans m8) m9 m10 t ⟨m7, m8⟩
  exact hm.self_of_nhds.2

variable {h : Fld I.window} {A : Curve} {M d c ε y a t τ : ℝ}

/-- **The start of the line of the edge** is on the side of the start of the path. -/
theorem edge_sideS (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (gr : Graph M A ((d : ℂ) * Complex.I)) (hA : A.Simple)
    (hEd : Edged p I j c ε y (I.edgeField p h c ε)) (ha : 0 < a) (hat : a < t) (ht : t < 1) (hs : (A.part a t).subarc (I.edgeLine p j c ε y h))
    (hτ : τ ∈ Ioo (0:ℝ) 1) (hE : (I.edgeLine p j c ε y h).run τ = A.run t) (hre : (ext A t).re = 0)
    (hH : ∃ u ∈ Ioo a t, ext A u ∈ I.openStrip ∧ Hold p I j A h u 0 ∧ Sided univ (full p j 0 A) u) :
    (d < (ext A t).im → y < (ext A t).im) ∧ ((ext A t).im < d → (ext A t).im < y) := by
  obtain ⟨g₀, Y₀, -, -, -, hin⟩ := id hEd
  obtain ⟨hEs, hEv⟩ := edge_closedS hin
  set E := I.edgeLine p j c ε y h with hEdef
  set b := (τ + 1) / 2 with hb
  have hb1 : b < 1 := by rw [hb]; linarith [hτ.2]
  have hτb : τ < b := by rw [hb]; linarith [hτ.2]
  have hb0 : 0 < b := hτ.1.trans hτb
  obtain ⟨g, Y, κ, he, hY, R⟩ := exists_runs hEs le_rfl hb0 hb1 hEd (part_sub E le_rfl hb0.le hb1.le)
  obtain ⟨p₀, q, hp0, hpq, hq1, -, k, k1, k2, kc, km, kt, kr, -⟩ := N79_1Nest.piece_change hA hEs ha.le hat ht.le hs
  have it : t ∈ Icc a t := ⟨hat.le, le_rfl⟩
  have ia : a ∈ Icc a t := ⟨le_rfl, hat.le⟩
  have hqτ : q = τ := hEs ⟨hp0.trans hpq.le, hq1⟩ ⟨hτ.1.le, hτ.2.le⟩ (by rw [← k2, kr t it, hE])
  subst hqτ
  have hkm : ∀ r ∈ Icc a t, k r ∈ Ico (0:ℝ) b := fun r hr => ⟨hp0.trans (kt hr).1, (kt hr).2.trans_lt hτb⟩
  have hI1 : ∀ r ∈ Icc a t, r ∈ Icc (0:ℝ) 1 := fun r hr => ⟨ha.le.trans hr.1, hr.2.trans ht.le⟩
  have hI2 : ∀ r ∈ Ico (0:ℝ) b, r ∈ Icc (0:ℝ) 1 := fun r hr => ⟨hr.1, hr.2.le.trans hb1.le⟩
  have hAE : ∀ r ∈ Icc a t, ext A r = ext E (k r) := fun r hr => by
    rw [Graph.ext_mid (hI1 r hr), Graph.ext_mid (hI2 _ (hkm r hr)), kr r hr]
  have R' : N79_1RulCal.Runs A Y c ε y a t (κ ∘ k) := by
    refine ⟨R.cont.comp (kc.mono Ico_subset_Icc_self) fun r hr => hkm r (Ico_subset_Icc_self hr), fun r hr r' hr' hrr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · exact R.mono (hkm r (Ico_subset_Icc_self hr)) (hkm r' (Ico_subset_Icc_self hr')) (km (Ico_subset_Icc_self hr) (Ico_subset_Icc_self hr') hrr)
    · exact R.time _ (hkm r (Ico_subset_Icc_self hr))
    · rw [hAE r (Ico_subset_Icc_self hr)]; exact R.pos _ (hkm r (Ico_subset_Icc_self hr))
    · exact R.near _ (hkm r (Ico_subset_Icc_self hr))
  obtain ⟨m, hm⟩ := runs_turn (p := p) (s := j) gr hY R' hat
  obtain ⟨u, hu, u1, u2, u3⟩ := hH
  have hm0 : m = 0 := Hold.unique hp hI (runs_hold hp hI hε h0 gr he hY R' hm hu u1) u2 u3
  subst hm0
  set β := (boundaryPassage p.q 0 Y.path).arg with hβ
  obtain ⟨S1, S2⟩ := hY.secants
  have hLA := N29_1.logSecants_spec gr.proper
  have iτ : q ∈ Ico (0:ℝ) b := ⟨hτ.1.le, hτb⟩
  -- the turn up to the contact
  have lim : logSecants univ (ext A) a t = β (κ p₀) (κ q) - π / 2 := by
    have l1 : Tendsto (fun w => logSecants univ (ext A) a w) (𝓝[<] t) (𝓝 (logSecants univ (ext A) a t)) := by
      have : ContinuousOn (fun w => logSecants univ (ext A) a w) (Ioi a) :=
        hLA.1.1.comp (f := fun w : ℝ => (a, w)) (by fun_prop) fun w hw => ⟨trivial, trivial, hw⟩
      exact (this.continuousAt (Ioi_mem_nhds hat)).tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun w => β (κ p₀) (κ (k w)) - π / 2) (𝓝[<] t) (𝓝 (β (κ p₀) (κ q) - π / 2)) := by
      have c1 : ContinuousOn (fun w => β (κ p₀) (κ (k w)) - π / 2) (Ioc a t) := by
        refine ContinuousOn.sub (S1.1.comp (f := fun w => (κ p₀, κ (k w))) (continuousOn_const.prodMk
          (R.cont.comp (kc.mono Ioc_subset_Icc_self) fun w hw => hkm w (Ioc_subset_Icc_self hw))) fun w hw => ?_) continuousOn_const
        refine ⟨R.time _ ⟨hp0, hpq.trans hτb⟩, R.time _ (hkm w (Ioc_subset_Icc_self hw)), R.mono ⟨hp0, hpq.trans hτb⟩ (hkm w (Ioc_subset_Icc_self hw)) ?_⟩
        rw [← k1]; exact km ia (Ioc_subset_Icc_self hw) hw.1
      have c2 := (c1 t ⟨hat, le_rfl⟩).tendsto
      rw [k2] at c2
      exact c2.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hat) Ioo_subset_Ioc_self))
    refine tendsto_nhds_unique l1 (l2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hat] with w hw
    have h1 := hm a w le_rfl hw.1 hw.2
    simp only [Function.comp, Int.cast_zero, mul_zero, add_zero, k1] at h1
    exact h1.symm
  -- the path
  have hz := N79_1RulCal.start_arg (p := p) (s := j) gr (ha.trans hat)
  obtain ⟨r1, r2⟩ := turn_range (v := ext A) (θ := fun u => logSecants univ (ext A) u t) ha.le hat gr.proper.cont.continuousOn
    (hLA.1.1.comp (f := fun u : ℝ => (u, t)) (by fun_prop) fun u hu => ⟨trivial, trivial, lt_of_le_of_lt hu.2 hat⟩)
    (fun u hu => hLA.1.2 (u, t) ⟨trivial, trivial, lt_of_le_of_lt hu.2 hat⟩)
    (fun u hu => by rw [Complex.sub_re, hre, sub_zero]; exact gr.re_nonneg hu.1) (by rw [gr.ext_zero, Complex.sub_re, hre]; simp) hz
  -- the line of the edge
  have hEq : ext E q = ext A t := by rw [hAE t it, k2]
  have hEp : ext E p₀ = ext A a := by rw [hAE a ia, k1]
  have i00 : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl, hb0⟩
  have hE0 : ext E 0 = (y : ℂ) * Complex.I := by
    rw [Graph.ext_mid ⟨le_rfl, zero_le_one⟩, hEdef, N79_1Clo.edgeLine_rot hin, (N79_1Clo.rot_run hin.simple).2, hin.start, N79_1Clo.rot_end]; rfl
  have hκ0 : κ 0 = 0 := by
    have h1 := R.pos 0 i00
    rw [hE0] at h1
    have h2 : value (Y.path.run (κ 0)) = 0 := by
      have h3 : (y : ℂ) * Complex.I = -Complex.I * ((-y : ℝ) : ℂ) := by push_cast; ring
      rw [h3] at h1
      have := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1
      simpa using this
    have h4 := R.time 0 i00
    refine hY.simple ⟨h4.1, h4.2.le⟩ ⟨le_rfl, zero_le_one⟩ ?_
    rw [hY.start, ← h2, N79_1Cross.pt_value (hY.finite _ h4)]
  have hκq : 0 < κ q := by have := R.mono i00 iτ hτ.1; rwa [hκ0] at this
  have hvc : ContinuousOn (ext E) (Icc 0 q) := by
    refine ((value_cont fun s hs => (hEv s hs).1).mono (Icc_subset_Icc_right hτ.2.le)).congr fun s hs => ?_
    exact Graph.ext_mid ⟨hs.1, hs.2.trans hτ.2.le⟩
  have hsub : ∀ u ∈ Icc 0 p₀, u ∈ Ico (0:ℝ) b ∧ u < q := fun u hu => ⟨⟨hu.1, hu.2.trans_lt (hpq.trans hτb)⟩, hu.2.trans_lt hpq⟩
  obtain ⟨s1, s2⟩ := turn_range (v := ext E) (θ := fun u => β (κ u) (κ q) - π / 2) hp0 hpq hvc
    (ContinuousOn.sub (S1.1.comp (f := fun u => (κ u, κ q)) ((R.cont.mono fun u hu => (hsub u hu).1).prodMk continuousOn_const)
      fun u hu => ⟨R.time _ (hsub u hu).1, R.time _ iτ, R.mono (hsub u hu).1 iτ (hsub u hu).2⟩) continuousOn_const)
    (fun u hu => by
      have h3 := argOf_quarter (S1.2 (κ u, κ q) ⟨R.time _ (hsub u hu).1, R.time _ iτ, R.mono (hsub u hu).1 iτ (hsub u hu).2⟩)
      convert h3 using 1
      rw [R.pos _ iτ, R.pos _ (hsub u hu).1]; simp only [Function.comp]; ring)
    (fun u hu => by
      rw [Complex.sub_re, hEq, hre, sub_zero, Graph.ext_mid (hI2 _ (hsub u hu).1)]; exact (hEv u (hI2 _ (hsub u hu).1)).2)
    (by rw [hE0, Complex.sub_re, hEq, hre]; simp) (by
      show |β (κ 0) (κ q) - π / 2| ≤ π / 2
      rw [hκ0, hβ, S2 _ ⟨hκq, (R.time _ iτ).2⟩, hY.start]
      set z := value (Y.path.run (κ q)) - value (pt 0) with hzd
      have hz0 : 0 ≤ z.im := by
        have := (R.near _ iτ).1
        rw [hzd, N79_1Cross.value_pt, sub_zero]; exact this
      have h5 := Complex.arg_nonneg_iff.2 hz0
      have h6 := Complex.arg_le_pi z
      rw [abs_le]; constructor <;> linarith)
  have hpi := Real.pi_pos
  have hA0 : (ext A 0).im = d := by rw [gr.ext_zero]; simp
  have hE0' : (ext E 0).im = y := by rw [hE0]; simp
  have hny : y ≠ (ext A t).im := fun e => by
    have h1 : ext E 0 = ext E q := by
      rw [hE0, hEq]
      exact Complex.ext (by rw [hre]; simp) (by rw [← e]; simp)
    rw [Graph.ext_mid ⟨le_rfl, zero_le_one⟩, Graph.ext_mid ⟨hτ.1.le, hτ.2.le⟩] at h1
    exact hτ.1.ne (hEs ⟨le_rfl, zero_le_one⟩ ⟨hτ.1.le, hτ.2.le⟩ (by
      rw [(hEv 0 ⟨le_rfl, zero_le_one⟩).1, (hEv q ⟨hτ.1.le, hτ.2.le⟩).1, h1]))
  constructor
  · intro h1
    by_contra hcon
    have h2 : (ext A t).im < y := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hny)
    have h3 := r1 (by rw [hA0]; exact h1) a ⟨ha.le, le_rfl⟩
    have h4 := s2 (by rw [hE0', hEq]; exact h2) p₀ ⟨hp0, le_rfl⟩
    simp only [hEq, hEp] at h3 h4
    linarith
  · intro h1
    by_contra hcon
    have h2 : y < (ext A t).im := lt_of_le_of_ne (not_lt.1 hcon) hny
    have h3 := r2 (by rw [hA0]; exact h1) a ⟨ha.le, le_rfl⟩
    have h4 := s1 (by rw [hE0', hEq]; exact h2) p₀ ⟨hp0, le_rfl⟩
    simp only [hEq, hEp] at h3 h4
    linarith

end IGBlueprint.Lib.N79_1Jrw
