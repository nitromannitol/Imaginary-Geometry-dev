import IGBlueprint.Lib.N79_1StubPrefix
import IGBlueprint.Lib.N79_1PrefixLine
import IGBlueprint.Lib.N17_2Chart

/-! A line whose image is the part of a path after the stub continues the stub: the stub continued along an
initial part of the line is a later initial part of the ray of the path, and every later initial part of the ray,
before the image of the line ends, is obtained in this way. -/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1StubAfter

open IGBlueprint

/-- Mapping `ofFun F` by a map continuous on a compact set that holds the curve maps its parametrization. -/
theorem map_ofFun_on {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {g : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hFK : ∀ u ∈ unitInterval, F u ∈ K) (hg : ContinuousOn g K) :
    (Curve.ofFun F).map g = Curve.ofFun (g ∘ F) := by
  have hR : ∀ u : unitInterval, N5_2.rawOf F u = F u := N1_2.ofFun_spec hF
  have e1 : Curve.ofFun F = Curve.ofRaw (N5_2.rawOf F) := rfl
  rw [e1, N17_2Chart.map_ofRaw hK (fun u => hR u ▸ hFK u u.2) hg, ← N5_2.ofFun_raw]
  refine N5_2.ofFun_congr fun u hu => ?_
  beta_reduce
  rw [projIcc_of_mem _ hu]
  exact congrArg g (hR ⟨u, hu⟩)

/-- A raw curve is constant where its clock parameter does not move. -/
theorem const_of_phr_eq {p : RawCurve} (hL : 0 < Curve.clock p 1) {a b : ℝ} (ha : a ∈ unitInterval)
    (hb : b ∈ unitInterval) (hab : a ≤ b) (heq : StrongMarkov.phr p a = StrongMarkov.phr p b) :
    ∀ s ∈ Icc a b, p (projIcc 0 1 zero_le_one s) = p (projIcc 0 1 zero_le_one a) := by
  have key := StrongMarkov.part_ofRaw hL ha hb hab
  rw [← heq] at key
  have htr := congrArg Curve.trace key
  have hcont : ContinuousOn (fun s => p (projIcc 0 1 zero_le_one (a + (b - a) * s))) unitInterval :=
    (p.continuous.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
  rw [N79_1StubPrefix.trace_part_image, N5_2.trace_ofFun hcont] at htr
  simp only [sub_self, zero_mul, add_zero] at htr
  have hall : ∀ s ∈ Icc a b, p (projIcc 0 1 zero_le_one s) =
      (Curve.ofRaw p).run (StrongMarkov.phr p a) := by
    intro s hs
    have hmem : p (projIcc 0 1 zero_le_one s) ∈
        (fun x => p (projIcc 0 1 zero_le_one (a + (b - a) * x))) '' unitInterval := by
      rcases hab.lt_or_eq with h | h
      · have hba : 0 < b - a := sub_pos.2 h
        refine ⟨(s - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hs.1) hba.le,
          (div_le_one hba).2 (by linarith [hs.2])⟩, ?_⟩
        show p (projIcc 0 1 zero_le_one (a + (b - a) * ((s - a) / (b - a)))) = _
        rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
      · have hsa : s = a := le_antisymm (h ▸ hs.2) hs.1
        refine ⟨0, by simp, ?_⟩
        show p (projIcc 0 1 zero_le_one (a + (b - a) * 0)) = _
        rw [mul_zero, add_zero, hsa]
    rw [← htr] at hmem
    obtain ⟨x, -, hx⟩ := hmem
    exact hx.symm
  intro s hs
  rw [hall s hs, hall a ⟨le_rfl, hab⟩]

/-- The clocks of a line and of the part of a path that is its image. -/
theorem read {F A : Curve} {g : Sph → Sph} {c d : ℝ} (hc : c ∈ unitInterval) (hd : d ∈ unitInterval)
    (hnot : F.run d ≠ F.run c) (hgc : ContinuousOn g A.trace) (hcut : A.map g = F.part c d) :
    ∃ (p : RawCurve) (φ : ℝ → ℝ), 0 < Curve.clock p 1 ∧
      (∀ s ∈ unitInterval, p (projIcc 0 1 zero_le_one s) = g (A.run s)) ∧
      (∀ T ∈ unitInterval, (A.part 0 T).map g = (F.part c d).part 0 (StrongMarkov.phr p T)) ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ α, φ α ∈ unitInterval) ∧ SurjOn φ unitInterval unitInterval ∧
      ∀ α ∈ unitInterval, (F.part c d).part 0 (φ α) = F.part c (c + (d - c) * α) := by
  obtain ⟨φ, hφ0, hφ1, -, hφm, hφs, -, hφp⟩ := N79_1PrefixLine.part_clock F hc hd hnot
  have h0I : (0 : ℝ) ∈ unitInterval := by simp
  set G : ℝ → Sph := fun s => g (A.run s) with hG
  have hmaps : ∀ s ∈ unitInterval, A.run s ∈ A.trace := fun s hs => ⟨s, hs, rfl⟩
  have hGc : ContinuousOn G unitInterval :=
    hgc.comp (N17_2Window.continuous_run A).continuousOn hmaps
  set p : RawCurve := ⟨fun s : unitInterval => G s, hGc.comp_continuous continuous_subtype_val fun s => s.2⟩
    with hp
  have hraw : A.map g = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hpG : ∀ s ∈ unitInterval, p (projIcc 0 1 zero_le_one s) = g (A.run s) := fun s hs => by
    rw [projIcc_of_mem zero_le_one hs]
    rfl
  have hL : 0 < Curve.clock p 1 := by
    by_contra hcon
    have hconst : p 1 = p 0 := by
      by_contra hne
      exact hcon (N5_2.clock_pos_of_ne p hne)
    have h1 : Curve.ofRaw p = F.part c d := by rw [← hraw, hcut]
    have hs1 := congrArg Curve.start h1
    have hf1 := congrArg Curve.finish h1
    rw [N1_1J.part_start, show (Curve.ofRaw p).start = p 0 from N4_3Rep.start_ofRaw p] at hs1
    rw [N1_1J.part_finish, show (Curve.ofRaw p).finish = p 1 from N4_3Rep.finish_ofRaw p] at hf1
    exact hnot (by rw [← hf1, ← hs1, hconst])
  refine ⟨p, φ, hL, hpG, fun T hT => ?_, hφ0, hφ1, hφm, hφs, fun α hα => ?_⟩
  · have key := StrongMarkov.part_ofRaw hL h0I hT hT.1
    rw [StrongMarkov.phr_zero hL, ← hraw, hcut] at key
    have hFc : ContinuousOn (fun s => A.run (0 + (T - 0) * s)) unitInterval :=
      ((N17_2Window.continuous_run A).comp (by fun_prop)).continuousOn
    have hmem : ∀ s ∈ unitInterval, 0 + (T - 0) * s ∈ unitInterval := fun s hs => by
      rw [zero_add, sub_zero]
      exact unitInterval.mul_mem hT hs
    have := map_ofFun_on hFc (g := g) (N5_4.isCompact_trace A) (fun s hs => hmaps _ (hmem s hs)) hgc
    rw [show A.part 0 T = Curve.ofFun fun s => A.run (0 + (T - 0) * s) from rfl, this, key]
    refine N1_2.ofFun_congr fun s hs => ?_
    exact (hpG _ (hmem s hs)).symm
  · have := hφp 0 h0I α hα hα.1
    rwa [hφ0, mul_zero, add_zero] at this

/-- The stub and the part of the path after it, up to a later time, make the initial part of the path. -/
theorem stub_join {F : Curve} {e : PlaneRay} {κ : ℝ → ℝ} (h : N77_2Fin.Kap e κ) (hF : e.path = F) {t0 u : ℝ}
    (hsingle : F.times (pt (e.η t0)) = {κ t0}) (hu : κ t0 < u) (hu1 : u ≤ 1) :
    (F.part 0 (κ t0)).join (F.part (κ t0) u) = F.part 0 u := by
  subst hF
  have hcI := h.mem t0
  have hd0 : 0 < u := hcI.1.trans hu
  have hd'u : u ∈ unitInterval := ⟨hd0.le, hu1⟩
  set c := κ t0 with hc
  set C := e.path.part 0 u with hC
  set τ := c / u with hτ
  have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hcI.1 hd0, (div_lt_one hd0).2 hu⟩
  have hmul : u * τ = c := mul_div_cancel₀ _ hd0.ne'
  have p1 : C.part 0 τ = e.path.part 0 c := by
    rw [hC, N1_1.part_part e.path hd'u ⟨hτI.1.le, hτI.2.le⟩, hmul]
  have p2 : C.part τ 1 = e.path.part c u := by
    rw [hC, N79_1StubPrefix.part_part_initial e.path hd'u ⟨hτI.1.le, hτI.2.le⟩ (by simp), hmul, mul_one]
  have hLC : 0 < N1_1.Lc C := by
    rw [hC, N1_1.Lc_part _ hd'u]
    exact mul_pos hd0 h.Lc_pos
  have hnc : ∃ y ∈ unitInterval, (C.part τ 1).run y ≠ (C.part τ 1).start := by
    refine ⟨1, by simp, fun hh => ?_⟩
    rw [p2] at hh
    have h1 : (e.path.part c u).finish = (e.path.part c u).start := hh
    rw [N1_1J.part_finish, N1_1J.part_start] at h1
    have hmem : u ∈ e.path.times (pt (e.η t0)) := by
      refine ⟨hd'u, ?_⟩
      rw [h1, hc, h.run]
    rw [hsingle] at hmem
    exact hu.ne' hmem
  have := N8_2Arc.join_part_of_ne C hτI hLC hnc
  rwa [p1, p2] at this

/-- The stub, the time at which the path reaches it, and the clock of the ray. -/
theorem stub_data {F : Curve} {e : PlaneRay} {t0 : ℝ} (hpath : e.path = F) (hg : e.generated)
    (hmono : StrictMono (e.capTime F)) (htop : Tendsto (e.capTime F) atTop (𝓝 1))
    (hsingle : F.times (pt (e.η t0)) = {e.capTime F t0}) :
    ∃ κ, N77_2Fin.Kap e κ ∧ (∀ s, e.capTime F s = κ s) ∧ e.prefixTo t0 = F.part 0 (κ t0) ∧
      F.firstTime {(e.prefixTo t0).finish} = κ t0 := by
  have hcob := N79_1StubPrefix.cobounded_of_clock hg hmono htop
  subst hpath
  obtain ⟨κ, h⟩ := N77_2Fin.exists_kap hg hcob
  have hκ : ∀ s, e.capTime e.path s = κ s := fun s => h.capTime_eq s
  have hcI := h.mem t0
  have hstub : e.prefixTo t0 = e.path.part 0 (κ t0) := (h.part_eq t0).symm
  have hfin : (e.prefixTo t0).finish = pt (e.η t0) := by
    rw [hstub, N1_1J.part_finish, h.run]
  refine ⟨κ, h, hκ, hstub, ?_⟩
  have hs : {t ∈ unitInterval | e.path.run t ∈ ({(e.prefixTo t0).finish} : Set Sph)} = {κ t0} := by
    rw [← hκ t0, ← hsingle, hfin]
    rfl
  unfold Curve.firstTime
  rw [hs, csInf_pair]
  exact min_eq_right hcI.2.le

/-- **The stub continued along an initial part of the line is a later initial part of the ray.** -/
theorem stub_continue {F A : Curve} {e : PlaneRay} {g : Sph → Sph} {t0 d T : ℝ}
    (hpath : e.path = F) (hg : e.generated) (hmono : StrictMono (e.capTime F))
    (htop : Tendsto (e.capTime F) atTop (𝓝 1))
    (hsingle : F.times (pt (e.η t0)) = {e.capTime F t0})
    (hgc : ContinuousOn g A.trace)
    (hcut : A.map g = F.part (F.firstTime {(e.prefixTo t0).finish}) d)
    (htd : e.capTime F t0 < d) (hd : d ≤ 1) (hT : T ∈ Icc (0 : ℝ) 1)
    (hnc0 : ∃ s ∈ Icc 0 T, g (A.run s) ≠ g (A.run 0))
    (hnc1 : ∃ s ∈ Icc T 1, g (A.run s) ≠ g (A.run T)) :
    ∃ t, t0 < t ∧ e.capTime F t ≤ d ∧ (e.prefixTo t0).join ((A.part 0 T).map g) = e.prefixTo t := by
  obtain ⟨κ, h, hκ, hstub, hfirst⟩ := stub_data hpath hg hmono htop hsingle
  rw [hfirst] at hcut
  rw [hκ] at htd hsingle
  set c := κ t0 with hc
  have hcI := h.mem t0
  have hc' : c ∈ unitInterval := ⟨hcI.1.le, hcI.2.le⟩
  have hdI : d ∈ unitInterval := ⟨(hcI.1.trans htd).le, hd⟩
  have hnot : F.run d ≠ F.run c := by
    intro hh
    have hmem : d ∈ F.times (pt (e.η t0)) := by
      refine ⟨hdI, ?_⟩
      rw [hh, hc, ← hpath, h.run]
    rw [hsingle] at hmem
    exact htd.ne' hmem
  obtain ⟨p, φ, hL, hpG, hmapT, hφ0, hφ1, -, hφs, hφp⟩ := read hc' hdI hnot hgc hcut
  have h0I : (0 : ℝ) ∈ unitInterval := by simp
  have h1I : (1 : ℝ) ∈ unitInterval := by simp
  obtain ⟨α, hα, hαT⟩ := hφs (StrongMarkov.phr_mem p T)
  have hα0 : 0 < α := by
    refine lt_of_le_of_ne hα.1 fun h0 => ?_
    obtain ⟨s, hs, hne⟩ := hnc0
    have h1 : StrongMarkov.phr p 0 = StrongMarkov.phr p T := by
      rw [StrongMarkov.phr_zero hL, ← hαT, ← h0, hφ0]
    have h2 := const_of_phr_eq hL h0I hT hT.1 h1 s hs
    rw [hpG s ⟨hs.1, hs.2.trans hT.2⟩, hpG 0 h0I] at h2
    exact hne h2
  have hα1 : α < 1 := by
    refine lt_of_le_of_ne hα.2 fun h0 => ?_
    obtain ⟨s, hs, hne⟩ := hnc1
    have h1 : StrongMarkov.phr p T = StrongMarkov.phr p 1 := by
      rw [StrongMarkov.phr_one hL, ← hαT, h0, hφ1]
    have h2 := const_of_phr_eq hL hT h1I hT.2 h1 s hs
    rw [hpG s ⟨hT.1.trans hs.1, hs.2⟩, hpG T hT] at h2
    exact hne h2
  have hdc : 0 < d - c := sub_pos.2 htd
  set u := c + (d - c) * α with hu
  have hcu : c < u := lt_add_of_pos_right _ (mul_pos hdc hα0)
  have hud : u < d := by
    have := mul_lt_of_lt_one_right hdc hα1
    linarith
  obtain ⟨t, ht⟩ := h.onto u ⟨hcI.1.trans hcu, hud.trans_le hd⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · exact h.mono.lt_iff_lt.1 (by rw [ht]; exact hcu)
  · rw [hκ, ht]
    exact hud.le
  · rw [hmapT T hT, ← hαT, hφp α hα, ← hu, hstub, stub_join h hpath (by rw [← hc]; exact hsingle) hcu
      (hud.le.trans hd), ← hpath, ← ht, h.part_eq]

/-- **A later initial part of the ray is the stub continued along the line.** -/
theorem stub_after {F A : Curve} {e : PlaneRay} {g : Sph → Sph} {t0 t d : ℝ}
    (hpath : e.path = F) (hg : e.generated) (hmono : StrictMono (e.capTime F))
    (htop : Tendsto (e.capTime F) atTop (𝓝 1))
    (hsingle : F.times (pt (e.η t0)) = {e.capTime F t0})
    (hgc : ContinuousOn g A.trace)
    (hcut : A.map g = F.part (F.firstTime {(e.prefixTo t0).finish}) d)
    (ht : t0 < t) (htd : e.capTime F t < d) (hd : d ≤ 1) (hend : F.run (e.capTime F t) ≠ F.run d) :
    ∃ T ∈ Ioo (0 : ℝ) 1, (e.prefixTo t0).join ((A.part 0 T).map g) = e.prefixTo t := by
  obtain ⟨κ, h, hκ, hstub, hfirst⟩ := stub_data hpath hg hmono htop hsingle
  rw [hfirst] at hcut
  rw [hκ] at htd hsingle hend
  set c := κ t0 with hc
  set u := κ t with hu
  have hcI := h.mem t0
  have huI := h.mem t
  have hc' : c ∈ unitInterval := ⟨hcI.1.le, hcI.2.le⟩
  have hcu : c < u := h.mono ht
  have hcd : c < d := hcu.trans htd
  have hdI : d ∈ unitInterval := ⟨(hcI.1.trans hcd).le, hd⟩
  have hnot : F.run d ≠ F.run c := by
    intro hh
    have hmem : d ∈ F.times (pt (e.η t0)) := by
      refine ⟨hdI, ?_⟩
      rw [hh, hc, ← hpath, h.run]
    rw [hsingle] at hmem
    exact hcd.ne' hmem
  obtain ⟨p, φ, hL, hpG, hmapT, hφ0, hφ1, hφm, -, hφp⟩ := read hc' hdI hnot hgc hcut
  have hdc : 0 < d - c := sub_pos.2 hcd
  set α := (u - c) / (d - c) with hα
  have hαI : α ∈ unitInterval :=
    ⟨div_nonneg (sub_nonneg.2 hcu.le) hdc.le, (div_le_one hdc).2 (by linarith)⟩
  have hαv : c + (d - c) * α = u := by rw [hα, mul_div_cancel₀ _ hdc.ne']; ring
  have hsurj : φ α ∈ StrongMarkov.phr p '' Icc (0 : ℝ) 1 := by
    refine intermediate_value_Icc zero_le_one (StrongMarkov.continuous_phr p).continuousOn ?_
    rw [StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL]
    exact hφm α
  obtain ⟨T, hT, hTu⟩ := hsurj
  have hTmap : (A.part 0 T).map g = F.part c u := by
    rw [hmapT T hT, hTu, hφp α hαI, hαv]
  have hfin : F.run u ≠ F.run c := by
    intro hh
    have hmem : u ∈ F.times (pt (e.η t0)) := by
      refine ⟨⟨huI.1.le, huI.2.le⟩, ?_⟩
      rw [hh, hc, ← hpath, h.run]
    rw [hsingle] at hmem
    exact hcu.ne' hmem
  refine ⟨T, ⟨lt_of_le_of_ne hT.1 fun h0 => ?_, lt_of_le_of_ne hT.2 fun h1 => ?_⟩, ?_⟩
  · have h2 := congrArg Curve.finish hTmap
    rw [hmapT T hT, ← h0, StrongMarkov.phr_zero hL, N1_1J.part_finish, N1_1J.part_finish,
      show (F.part c d).run 0 = F.run c from N1_1J.part_start F c d] at h2
    exact hfin h2.symm
  · have h2 := congrArg Curve.finish hTmap
    rw [hmapT T hT, h1, StrongMarkov.phr_one hL, N1_1J.part_finish, N1_1J.part_finish,
      show (F.part c d).run 1 = F.run d from N1_1J.part_finish F c d] at h2
    exact hend h2.symm
  · rw [hTmap, hstub, stub_join h hpath (by rw [← hc]; exact hsingle) hcu (huI.2.le), ← hpath, hu, h.part_eq]

end IGBlueprint.Lib.N79_1StubAfter
