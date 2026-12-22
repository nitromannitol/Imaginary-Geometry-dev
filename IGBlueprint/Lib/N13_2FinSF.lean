import IGBlueprint.Lib.N13_2FinSE
import IGBlueprint.Lib.N13_1FinCmp

/-!
# Node 13.2: a chord follows a stub

`follow`: a chord of a word without marks at the origin, all partial sums at least `avoid k`, begins with positive
probability by following a given list of open sets which a given stub follows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The segment between two points of the plane. -/
def sg (z w : ℂ) (t : ℝ) : ℂ := z + (t : ℂ) * (w - z)

theorem sg_cont (z w : ℂ) : Continuous (sg z w) := by unfold sg; fun_prop

theorem sg_dist {z p : ℂ} {t : ℝ} (ht : t ≤ 1) : dist (sg z p t) p = (1 - t) * dist z p := by
  rw [dist_eq_norm, dist_eq_norm, show sg z p t - p = ((1 - t : ℝ) : ℂ) * (z - p) by unfold sg; push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

theorem sg_inj {z w : ℂ} (h : z ≠ w) : Function.Injective (sg z w) := fun s t e => by
  have h1 : (s : ℂ) * (w - z) = t * (w - z) := add_left_cancel e
  exact_mod_cast mul_right_cancel₀ (sub_ne_zero.2 h.symm) h1

/-- **A segment to the first visit.** A point of the sphere of a disk is joined with a closed set that contains the
center, by an arc inside the open disk. -/
theorem first_seg {z p : ℂ} {ρ : ℝ} (hz : dist z p ≤ ρ) {A : Set Sph} (hA : IsClosed A) (hp : pt p ∈ A)
    (hzA : pt z ∉ A) : ∃ e : Curve, e.Simple ∧ e.start = pt z ∧ e.finish ∈ A ∧
      (∀ q ∈ e.trace, q ∈ A → q = e.finish) ∧ ∀ q ∈ e.trace, q ≠ pt z → q ∈ pt '' ball p ρ := by
  have hne : z ≠ p := fun h => hzA (h ▸ hp)
  set T : Set ℝ := {t ∈ Icc 0 1 | pt (sg z p t) ∈ A} with hT
  have hTc : IsClosed T := isClosed_Icc.inter (hA.preimage (OnePoint.continuous_coe.comp (sg_cont z p)))
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simpa [sg] using hp⟩
  have hb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have hs := hTc.csInf_mem ⟨1, h1T⟩ hb
  set s := sInf T with hsd
  have hs0 : 0 < s := hs.1.1.lt_of_ne fun e => hzA (by have := hs.2; rw [← e] at this; simpa [sg] using this)
  have hc : Continuous fun t => sg z p (s * t) := (sg_cont z p).comp (continuous_const.mul continuous_id)
  have htr := cv_trace hc
  refine ⟨cv _ hc, cv_simple hc fun x _ y _ e => mul_left_cancel₀ hs0.ne' (sg_inj hne e), ?_, ?_, ?_, ?_⟩
  · rw [cv_start]; simp [sg]
  · rw [cv_finish]; simpa using hs.2
  · rw [htr, cv_finish]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hq
    have h2 : s ≤ s * u := csInf_le hb ⟨⟨mul_nonneg hs0.le hu.1, (mul_le_of_le_one_right hs0.le hu.2).trans hs.1.2⟩, hq⟩
    have h3 : u = 1 := le_antisymm hu.2 (by nlinarith)
    rw [h3]
  · rw [htr]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hq
    have hu0 : 0 < u := hu.1.lt_of_ne fun e => hq (by rw [← e]; simp [sg])
    have h4 : s * u ≤ 1 := (mul_le_of_le_one_right hs0.le hu.2).trans hs.1.2
    refine ⟨_, ?_, rfl⟩
    rw [mem_ball, sg_dist h4]
    have h5 : 0 < dist z p := dist_pos.2 hne
    nlinarith [mul_pos hs0 hu0]

/-- A closed disk around a point of the half-plane. -/
theorem exists_disk {Q : Set Sph} (hQ : IsOpen Q) {p : ℂ} (hp : pt p ∈ Q) (hpH : p ∈ H) :
    ∃ ρ > 0, pt '' closedBall p ρ ⊆ Q ∩ half := by
  have ho : IsOpen (pt ⁻¹' Q ∩ H) := (hQ.preimage OnePoint.continuous_coe).inter N1_1.isOpen_H
  obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds ⟨hp, hpH⟩)
  refine ⟨ρ, hρ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(h hz).1, mem_half.2 (h hz).2⟩

/-- **One more set.** -/
theorem step {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (h0 : ∀ s, σ s 0 = 0)
    (hσ : ∀ s j, avoid k ≤ σ s j) {V W : Set Sph} {l : List (Set Sph)}
    (IH : ∀ (S : Shp) (σ : Vals S), (∀ s, σ s 0 = 0) → (∀ s j, avoid k ≤ σ s j) → ∀ h : SphereMap,
      ContinuousOn h (closure half) → ∀ a, Stub a → Trk ((W :: l).map (pull h)) a → ∀ N, IsOpen N → a.finish ∈ N →
        chordal k (S.word σ) (Ev ((W :: l).map (pull h)) N) ≠ 0)
    {a : Curve} (ha : Stub a) (ht : Trk (V :: W :: l) a) (ho : ∀ U ∈ V :: W :: l, IsOpen U) {N : Set Sph}
    (hN : IsOpen N) (haN : a.finish ∈ N) : chordal k (S.word σ) (Ev (V :: W :: l) N) ≠ 0 := by
  rcases ht.2 with ⟨h, -⟩ | ⟨a₁, a₂, hab, e, hn1, h1V, ht2⟩
  · simp at h
  have hVo := ho V (by simp)
  obtain ⟨θ, hθ, e1, e2, s1, s2⟩ := parts_of (e ▸ ha.simple) hab hn1 ht2.ne
  rw [← e] at e1 e2
  have sb1 : Stub a₁ := e1 ▸ stub_part ha hθ.1 hθ.2.le
  have t1 : a₁.trace = a.run '' Icc 0 θ := by rw [← e1, N15_1.trace_part a le_rfl hθ.1.le hθ.2.le]
  have t2 : a₂.trace = a.run '' Icc θ 1 := by rw [← e2, N15_1.trace_part a hθ.1.le hθ.2.le le_rfl]
  have h2H : a₂.trace ⊆ half := by
    rw [t2]
    have h3 : Icc θ 1 ⊆ Ioc 0 1 := fun u hu => ⟨hθ.1.trans_le hu.1, hu.2⟩
    exact (image_mono h3).trans ha.sub
  have h12 : ∀ q ∈ a₁.trace, q ∈ a₂.trace → q = a₂.start := by
    rw [t1, t2]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e'⟩
    have h3 := ha.simple ⟨hθ.1.le.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans hθ.2.le⟩ e'
    rw [← e2, N31_6.start_part]
    congr 1
    exact le_antisymm hx.2 (h3 ▸ hy.1)
  obtain ⟨G, hGo, hsG, hGW, hG⟩ := ht2.tail s2 (ho W (by simp))
  -- the disk around the junction
  set p := value a₂.start with hp
  have hpp : pt p = a₂.start := N17_2Chart.pt_value fun e' => pole_half (e' ▸ h2H (start_mem a₂))
  have hpH : p ∈ H := mem_half.1 (hpp ▸ h2H (start_mem a₂))
  have hpV : a₂.start ∈ V := by rw [← hab]; exact h1V (finish_mem a₁)
  obtain ⟨ρ, hρ, hdisk⟩ := exists_disk (hVo.inter hGo) (p := p) (by rw [hpp]; exact ⟨hpV, hsG⟩) hpH
  set D := pt '' closedBall p ρ with hD
  set B := pt '' ball p ρ with hB
  have hBo : IsOpen B := OnePoint.isOpenMap_coe _ isOpen_ball
  have hBD : B ⊆ D := image_mono ball_subset_closedBall
  have hDc : IsClosed D := ((isCompact_closedBall p ρ).image OnePoint.continuous_coe).isClosed
  have hpB : a₂.start ∈ B := by rw [hB]; exact ⟨p, mem_ball_self hρ, hpp⟩
  have hpole : pole ∉ a₁.trace := by
    rintro ⟨u, hu, hu'⟩
    exact sb1.ne_pole hu hu'
  obtain ⟨Q₁, Q₂, hQ1, hQ2, hQp, hQa, hQd⟩ := SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := pole))
    (isCompact_Icc.image (N17_2Window.continuous_run a₁)) (Set.disjoint_singleton_left.2 hpole)
  set O := V ∩ (B ∪ a₂.traceᶜ) ∩ Q₂ with hOd
  have hOo : IsOpen O := (hVo.inter (hBo.union (Stub.closed a₂).isOpen_compl)).inter hQ2
  have h1O : a₁.trace ⊆ O := fun q hq => by
    refine ⟨⟨h1V hq, ?_⟩, hQa hq⟩
    by_cases hq2 : q ∈ a₂.trace
    · exact Or.inl (h12 q hq hq2 ▸ hpB)
    · exact Or.inr hq2
  have hK : Met (Oᶜ ∪ D) := met_of hOo (h1O (sb1.start ▸ start_mem a₁)) hQ1 (hQp rfl)
    (hQd.mono_right inter_subset_right) hDc fun h => Stub.zero_nmem (hdisk h).2
  have hone := one_step hk h0 hσ sb1 hOo h1O hBo (hab ▸ hpB)
  refine restart_pos hk hσ hK (G := {b | b.trace ⊆ V ∧ b.finish ∈ D ∧ Disjoint b.trace B ∧
    Disjoint b.trace a₂.trace}) (fun hnull => hone ?_) ?_
  · -- the good stubs
    refine measure_mono_null (t := {X | X.through (Oᶜ ∪ D) ∈ {b : Curve | b.trace ⊆ V ∧ b.finish ∈ D ∧
      Disjoint b.trace B ∧ Disjoint b.trace a₂.trace}} ∪ {X | ¬ Middle X}) (fun X hX => ?_)
      (measure_union_null hnull (ae_iff.1 (ae_mid hk hσ)))
    by_cases hm : Middle X
    swap; · exact Or.inr hm
    obtain ⟨t, ht, htB, htO⟩ := hX
    obtain ⟨f0, f1, f2, f3, f4⟩ := first_stub hK hm
    set τ := X.firstTime (Oᶜ ∪ D) with hτ
    have hτt : τ ≤ t := by
      by_contra hcon
      exact f3 t ⟨ht.1.le, not_le.1 hcon⟩ (Or.inr (hBD htB))
    have htr : (X.through (Oᶜ ∪ D)).trace = X.run '' Icc 0 τ := N15_1.trace_part X le_rfl f0.le f1.le
    have hsubO : (X.through (Oᶜ ∪ D)).trace ⊆ O := by
      rw [htr]; exact (image_mono (Icc_subset_Icc_right hτt)).trans htO
    have hfin : (X.through (Oᶜ ∪ D)).finish = X.run τ := N31_6.finish_part X 0 τ
    have hfD : X.run τ ∈ D := f2.resolve_left fun h => h (htO ⟨τ, ⟨f0.le, hτt⟩, rfl⟩)
    have hB' : Disjoint (X.through (Oᶜ ∪ D)).trace B := by
      rw [htr, Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ hvB
      rcases hv.2.lt_or_eq with h | h
      · exact f3 v ⟨hv.1, h⟩ (Or.inr (hBD hvB))
      · rw [h] at hvB
        have h5 : ∀ᶠ x in 𝓝[<] τ, X.run x ∈ B :=
          ((N17_2Window.continuous_run X).tendsto τ).mono_left nhdsWithin_le_nhds (hBo.mem_nhds hvB)
        obtain ⟨x, hx, hx'⟩ := (h5.and (Ico_mem_nhdsLT f0)).exists
        exact f3 x hx' (Or.inr (hBD hx))
    refine Or.inl ⟨fun q hq => (hsubO hq).1.1, by rw [hfin]; exact hfD, hB', ?_⟩
    rw [Set.disjoint_left]
    intro q hq hq2
    rcases (hsubO hq).1.2 with h | h
    · exact Set.disjoint_left.1 hB' hq h
    · exact h hq2
  · -- the rest of the path
    rintro b ⟨hbV, ⟨z, hz, hbz⟩, hbB, hb2⟩ sb
    obtain ⟨h, r, hs⟩ := exists_slit sb
    refine ⟨h, r, hs, ?_⟩
    have hzA : pt z ∉ a₂.trace := hbz ▸ Set.disjoint_left.1 hb2 (finish_mem b)
    obtain ⟨e', he1, he2, ⟨u, hu, hu'⟩, he4, he5⟩ := first_seg (mem_closedBall.1 hz) (Stub.closed a₂)
      (by rw [hpp]; exact start_mem a₂) hzA
    have heD : e'.trace ⊆ D := fun q hq => by
      by_cases hqz : q = pt z
      · rw [hqz]; exact ⟨z, hz, rfl⟩
      · exact hBD (he5 q hq hqz)
    have heG : e'.trace ⊆ G := fun q hq => (hdisk (heD hq)).1.2
    obtain ⟨hu1, htail⟩ := hG u hu (hu'.symm ▸ heG (finish_mem e'))
    have t3 : (a₂.part u 1).trace ⊆ a₂.trace := by
      rw [N15_1.trace_part a₂ hu.1 hu1.le le_rfl]
      exact image_mono (Icc_subset_Icc_left hu.1)
    obtain ⟨c1, c2, c3, c4⟩ := connect hs s2 hu.1 hu1 he1 (he2.trans hbz) hu'.symm
      (fun q hq hq' => hu'.symm ▸ he4 q hq (t3 hq'))
      (fun q hq hq' => ⟨(hdisk (heD hq)).2, fun h' => Set.disjoint_left.1 hbB h' (he5 q hq (by rwa [hbz]))⟩)
      (fun q hq => ⟨h2H (t3 hq), fun h' => Set.disjoint_left.1 hb2 h' (t3 hq)⟩)
    have hd : Trk (W :: l) (e'.join (a₂.part u 1)) :=
      htail.prepend (heG.trans hGW) c1 (by rw [he2]; exact fun h' => hzA (t3 h'))
    have hfin : (e'.join (a₂.part u 1)).finish = a.finish := by
      rw [N42_1Fin.finish_join c1, N31_6.finish_part, e, N42_1Fin.finish_join hab]; rfl
    have hW0 : ∀ s, (cutW (r := r) (hr := hs.pos) (hm := hs.mono) σ) s 0 = 0 := fun s => rfl
    have hWσ := cutW_ge hk hσ (r := r) (hr := hs.pos) (hm := hs.mono)
    have hfine := hs.fine sb
    have hmain := chart_ev hk hWσ hfine (fun U hU => ho U (List.mem_cons_of_mem _ hU))
      (fun a ha h' N hN hN' => IH _ _ hW0 hWσ h hfine.cont a ha h' N hN hN') c2 c3 c4 hd hN (by rw [hfin]; exact haN)
    rw [cutD, tl_chordal hk.1 _ hW0]
    exact fun h' => hmain (measure_mono_null (fun C hC => ev_cons sb hs hbV hC) h')

/-- **A chord follows a stub**, when there are no marks at the origin. -/
theorem follow {k : ℝ} (hk : ordinary k) : ∀ (n : ℕ) (l : List (Set Sph)), l.length = n → ∀ (S : Shp) (σ : Vals S),
    (∀ s, σ s 0 = 0) → (∀ s j, avoid k ≤ σ s j) → (∀ V ∈ l, IsOpen V) → ∀ a, Stub a → Trk l a → ∀ N, IsOpen N →
      a.finish ∈ N → chordal k (S.word σ) (Ev l N) ≠ 0
  | 0, l, hl, _, _, _, _, _, _, _, ht, _, _, _ => by
    rw [List.length_eq_zero_iff.1 hl] at ht; exact ht.elim
  | n + 1, l, hl, S, σ, h0, hσ, ho, a, ha, ht, N, hN, haN => by
    match l, hl with
    | [V], _ =>
      have hV : a.trace ⊆ V := by
        rcases ht.2 with ⟨-, h⟩ | ⟨_, _, -, -, -, -, h⟩
        · exact h
        · exact h.elim
      refine fun hnull => one_step hk h0 hσ ha (ho V (by simp)) hV hN haN (measure_mono_null
        (t := Ev [V] N ∪ {X | ¬ Middle X}) (fun X hX => ?_)
        (measure_union_null hnull (ae_iff.1 (ae_mid hk hσ))))
      by_cases hm : Middle X
      · obtain ⟨t, ht, h1, h2⟩ := hX
        exact Or.inl (ev_one hm.2.1 ht h1 h2)
      · exact Or.inr hm
    | V :: W :: l, hl =>
      refine step hk h0 hσ (fun S σ h0 hσ h hc a ha ht N hN haN => ?_) ha ht ho hN haN
      refine follow hk n _ (by simpa using hl) S σ h0 hσ ?_ a ha ht N hN haN
      intro U hU
      obtain ⟨U', hU', rfl⟩ := List.mem_map.1 hU
      exact (pull_spec hc (ho U' (List.mem_cons_of_mem _ hU'))).1

end IGBlueprint.Lib.N13_2Fin
