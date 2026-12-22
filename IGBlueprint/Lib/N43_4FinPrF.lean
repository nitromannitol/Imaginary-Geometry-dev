import IGBlueprint.Lib.N43_4FinPrC
import IGBlueprint.Lib.N43_4FinPrL
import IGBlueprint.Lib.N43_4FinPrQ
import IGBlueprint.Lib.N14_1Meas

/-!
# Node 43.4: a second ray with the same end as a wrong first ray

`wrong_pair`: after a wrong landing of the positive colour, a ray of either colour which ends at the landing point has met the first
ray. Otherwise it is a ray in the slit, and there it would land at `0` or at `M other`, against the test of 25.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6 path_of_fine lands_iff mem_late neBot_late)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR decR_encR)
open IGBlueprint.Lib.N43_1Fin (given_all)

variable {K : ℝ} {w : Word} {z v : ℂ}

/-- The end of the curve is the end of the positions. -/
theorem Rep.finish_eq {k θ : ℝ} {b : Steps} {h : HField} {c : Curve} {q : Sph} (hr : Rep k θ b z h c q) (hc : c.Simple)
    (hs : c.start = pt z) (ho : c.openTrace ⊆ half) (hf : c.finish ∉ half) : c.finish = q := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h3 : c.run (1 / 2) ∈ half := ho ⟨_, h2, rfl⟩
  have h2' : (1 / 2 : ℝ) ∈ unitInterval := ⟨h2.1.le, h2.2.le⟩
  rcases hr.tail _ h2' h3 with h4 | ⟨t, -, -, h5⟩
  · exact absurd (hc h2' ⟨le_rfl, zero_le_one⟩ (h4.trans hs.symm)) h2.1.ne'
  · have h6 : c.run 1 ∈ c.run '' Icc (1 / 2) 1 := ⟨1, ⟨h2.2.le, le_rfl⟩, rfl⟩
    rw [h5] at h6
    rcases h6 with h6 | ⟨t', ht', h7⟩
    · exact h6
    · exact absurd ⟨_, hr.path.maps ht'.1, h7⟩ hf

/-- What is used of one ray. -/
structure One (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) : Prop where
  simple : (halfPath k θ b z h).Simple
  start : (halfPath k θ b z h).start = pt z
  inside : (halfPath k θ b z h).openTrace ⊆ half
  finish : (halfPath k θ b z h).finish ∉ half
  rep : Rep k θ b z h (halfPath k θ b z h) (halfPath k θ b z h).finish

theorem ae_one {k θ : ℝ} {b : Steps} (hk : flowing k) (hk2 : k ≤ 2) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, One k θ b z h := by
  filter_upwards [rayStep k θ b z hk.1 hk2 hb hz, ae_rep (θ := θ) hk (by linarith) hb hz] with h ⟨h1, h2, h3, h4⟩ ⟨⟨_, _, _, h5⟩, _⟩
  exact ⟨h1, h2, h3, h4, by rw [h5.finish_eq h1 h2 h3 h4]; exact h5⟩

/-- A point of a ray in the half-plane is its start or a point of the open trace. -/
theorem One.split {k θ : ℝ} {b : Steps} {h : HField} (o : One k θ b z h) {p : Sph} (hp : p ∈ (halfPath k θ b z h).trace) (hin : p ∈ half) :
    p = pt z ∨ p ∈ (halfPath k θ b z h).openTrace := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.eq_or_lt with h0 | h0
  · left; rw [← h0]; exact o.start
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1] at hin; exact absurd hin o.finish
  · exact .inr ⟨t, ⟨h0, h1⟩, rfl⟩

theorem mem_trace_live {k θ : ℝ} {b : Steps} {h : HField} (o : One k θ b z h) (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h))
    {t : ℝ} (ht : t ∈ N43_2Fin.Lv k θ b z h) (hn : ∀ n, (Ray.geometry hWin z (halfRay k θ b z h) n).Prefix (halfPath k θ b z h)) :
    pt (N43_2Fin.Xr k θ b z h t) ∈ (halfPath k θ b z h).trace := by
  obtain ⟨n, hn'⟩ := ht
  obtain ⟨g1, g2⟩ := N43_2Fin.trk_fine hf n
  have h1 : pt (N43_2Fin.Xr k θ b z h t) ∈ (Ray.geometry hWin z (halfRay k θ b z h) n).trace := by
    rw [g2, N43_1Fin.Trk.trace_crv]; exact ⟨_, Or.inr ⟨t, hn', rfl⟩, rfl⟩
  exact N2_3.trace_prefix (hn n) h1

/-- **The second ray in the slit**, for one field. -/
theorem slit_contra {k θ : ℝ} {b₀ b : Steps} {a : ArmInput} {l : ArmSlit} {u : ℂ} {g h : HField} (hA : Arc a) (hl : l.valid a)
    (hv : pt v ∉ a.first.trace) (o : One k θ b₀ v h) (hf : N28_2Fin.Fine (around hWin v) (halfRay k θ b₀ v h))
    (hn : ∀ n, (Ray.geometry hWin v (halfRay k θ b₀ v h) n).Prefix (halfPath k θ b₀ v h))
    (hu : u ∈ H) (hcov : (∀ t ∈ N43_2Fin.Lv k θ b₀ v h, pt (N43_2Fin.Xr k θ b₀ v h t) ∈ l.chart '' half) →
      ∀ t ∈ N43_2Fin.Lv k θ b₀ v h, ∃ s : ℂ, (s = u ∨ ∃ r ∈ N43_2Fin.Lv k θ b u g, s = N43_2Fin.Xr k θ b u g r) ∧
        l.chart (pt s) = pt (N43_2Fin.Xr k θ b₀ v h t))
    (o' : One k θ b u g) (hf' : N28_2Fin.Fine (around hWin u) (halfRay k θ b u g))
    (hno : ¬ N43_2Fin.Lands k θ b u g (realPt 0) ∧ ¬ N43_2Fin.Lands k θ b u g (realPt (l.M l.other)))
    (he : (halfPath k θ b₀ v h).finish = a.first.finish) : ¬ Disjoint a.first.trace ((halfPath k θ b₀ v h).trace ∩ half) := by
  intro hd
  have h1 : ∀ t ∈ N43_2Fin.Lv k θ b₀ v h, pt (N43_2Fin.Xr k θ b₀ v h t) ∈ l.chart '' half := fun t ht => by
    rw [chart_half hl]
    have h2 : pt (N43_2Fin.Xr k θ b₀ v h t) ∈ half := ⟨_, o.rep.path.maps ht, rfl⟩
    exact ⟨h2, fun h3 => Set.disjoint_left.1 hd h3 ⟨mem_trace_live o hf ht hn, h2⟩⟩
  have hP := o.rep.path
  have := neBot_late hP.ne hP.op
  have hm : MapsTo l.chart half half := fun p hp => by
    have : l.chart p ∈ l.chart '' half := ⟨p, hp, rfl⟩
    rw [chart_half hl] at this; exact this.1
  have h2 := end_of_cover (f := l.chart) (Y := fun t => pt (N43_2Fin.Xr k θ b₀ v h t)) (F := late (N43_2Fin.Lv k θ b₀ v h)) o'.rep.path hu
    (fun t ht => trk_live hf' ht) (fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩) o'.rep.end_mem o'.rep.lim (chart_cont hl) hm
    o.rep.lim o.finish ((mem_late hP.ne).2 (by
      obtain ⟨t₀, ht₀⟩ := hP.ne
      exact ⟨t₀, ht₀, fun t ht => hcov h1 t ht.1⟩))
  rw [he, hA.finish] at h2
  rcases chart_fiber hA hl o'.rep.end_mem h2 with e | e
  · exact hno.1 (lands_iff.2 (e ▸ o'.rep.lim))
  · exact hno.2 (lands_iff.2 (e ▸ o'.rep.lim))

/-- **On one fibre.** -/
theorem fiber_pair (R : R25.Repaired25_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hv : v ∈ H) {θ : ℝ} {h : HField} {l : ArmSlit}
    (hA : Arc (inp K w z h)) (hl : l.valid (inp K w z h)) (hs : (l.steps (inp K w z h)).valid) (hx : w.cum .right (inp K w z h).x < 0)
    (hnv : pt v ∉ (inp K w z h).first.trace) {Q : Measure HField}
    (hlaw : HasLawOn Q (fun x => shift (l.actual (inp K w z x)) (-(pang * chi (dual K)))) (low l (inp K w z h)).law) :
    ∀ᵐ x ∂Q, Arc (inp K w z x) → l.valid (inp K w z x) → pt v ∉ (inp K w z x).first.trace → One (dual K) θ (w.unsigned K) v x →
      Phys (dual K) θ (w.unsigned K) v x →
      (∀ n, (Ray.geometry hWin v (halfRay (dual K) θ (w.unsigned K) v x) n).Prefix (halfPath (dual K) θ (w.unsigned K) v x)) →
      (halfPath (dual K) θ (w.unsigned K) v x).finish = (inp K w z x).first.finish →
      ¬ Disjoint (inp K w z x).first.trace ((halfPath (dual K) θ (w.unsigned K) v x).trace ∩ half) := by
  have hk := dual_flowing hK
  have hlow := low_valid hs
  have hsub : l.chart '' half ⊆ half := by rw [chart_half hl]; exact diff_subset
  obtain ⟨u, hu, -, d1⟩ := chart_covers (θ := θ) (b₀ := w.unsigned K) (v := v) hk.1 hlow (chart_uni hA hl) hsub (chart_lift hA hl)
    (by rw [chart_half hl]; exact ⟨⟨v, hv, rfl⟩, hnv⟩)
  have d2 := no_land R hK hA hl hw hx hs θ hu
  have d3 := ae_one (θ := θ) hk.1 hk.2 hlow hu
  have d4 := N43_2Fin.ae_fine_half (θ := θ) hk.1 hlow hu
  have d5 := d1.and (d2.and (d3.and d4))
  rw [← hlaw.2] at d5
  filter_upwards [ae_of_ae_map hlaw.1 d5] with x ⟨g1, g2, g3, g4⟩ x1 x2 x3 x4 x5 x6 x7
  exact slit_contra x1 x2 x3 x4 x5.1 x6 hu (fun hin => g1 x (field_eq (a := inp K w z x) x1 x2) x5 hin) g3 g4 g2 x7

attribute [local instance] N14_1.sph_borelM CurveBorel.sphMetric CurveBorel.sph_secondCountable in
/-- The event in its measurable form. -/
theorem null_pair (hK : 8 ≤ K) (hz : z ∈ H) (hv : v ∈ H) (c : Side) {P : Measure HField} (hP : P ≤ (w.unsigned K).law) :
    NullMeasurableSet {h | ((inp K w v h).initial c).finish = (inp K w z h).first.finish →
      ¬ Disjoint (inp K w z h).first.openTrace ((inp K w v h).initial c).trace} P := by
  have hm : AEMeasurable (fun h => ((inp K w z h).first, (inp K w v h).initial c)) P :=
    ((aem_initial (w := w) hK hz .left).prodMk (aem_initial (w := w) hK hv c)).mono_measure hP
  have h1 : MeasurableSet {p : Curve × Curve | p.2.finish = p.1.finish → ¬ Disjoint p.1.openTrace p.2.trace} :=
    (measurableSet_eq_fun (N43_3Fin.measurable_finish.comp measurable_snd) (N43_3Fin.measurable_finish.comp measurable_fst)).imp
      N14_1.measurableSet_disjoint_openTrace.compl
  exact hm.nullMeasurableSet_preimage h1

/-- What is used on the fibres of the two rays. -/
structure Both (K : ℝ) (w : Word) (z v : ℂ) (θ : ℝ) (h : HField) : Prop where
  one : One (dual K) pang (w.unsigned K) z h
  two : One (dual K) θ (w.unsigned K) v h
  off : pt v ∉ (inp K w z h).first.trace
  off' : pt z ∉ (halfPath (dual K) θ (w.unsigned K) v h).trace
  phys : Phys (dual K) θ (w.unsigned K) v h
  pre : ∀ n, (Ray.geometry hWin v (halfRay (dual K) θ (w.unsigned K) v h) n).Prefix (halfPath (dual K) θ (w.unsigned K) v h)

theorem ae_both (hK : 8 ≤ K) (hz : z ∈ H) (hv : v ∈ H) (hne : z ≠ v) (θ : ℝ) : ∀ᵐ h ∂(w.unsigned K).law, Both K w z v θ h := by
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have p6 : ∀ᵐ h ∂(w.unsigned K).law, ∀ n, (Ray.geometry hWin v (halfRay (dual K) θ (w.unsigned K) v h) n).Prefix
      (halfPath (dual K) θ (w.unsigned K) v h) :=
    (ae_rep (θ := θ) hk.1 (by linarith [hk.2]) hb hv).mono fun h hh => hh.2
  filter_upwards [ae_one (θ := pang) hk.1 hk.2 hb hz, ae_one (θ := θ) hk.1 hk.2 hb hv, polarStep _ pang _ z v hk.1.1 hk.2 hb hz hv hne,
    polarStep _ θ _ v z hk.1.1 hk.2 hb hv hz hne.symm, ae_phys (θ := θ) hk.1 hb hv, p6] with h h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **On the event of a wrong landing**, in the measurable form. -/
theorem wr_pair (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hv : v ∈ H) (hne : z ≠ v)
    (c : Side) :
    ∀ᵐ h ∂wr K w z, ((inp K w v h).initial c).finish = (inp K w z h).first.finish →
      ¬ Disjoint (inp K w z h).first.openTrace ((inp K w v h).initial c).trace := by
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law (dual_flowing hK).1 (steps_valid K w)
  have hfin : IsFiniteMeasure (wr K w z) := by unfold wr; infer_instance
  have hB : ∀ᵐ h ∂wr K w z, Both K w z v c.θ h := ae_restrict_of_ae (ae_both hK hz hv hne c.θ)
  obtain ⟨Q, hQ, hF⟩ := slit_fibres R hR hK hw hz
  refine ae_back hQ (null_pair hK hz hv c Measure.restrict_le_self) ?_
  filter_upwards [hF, given_all hQ hB] with s a1 a2
  obtain ⟨h, l, c1, c2⟩ := a1 _ a2
  filter_upwards [fiber_pair (θ := c.θ) R hK hw hv c2.arc c2.valid c2.steps c2.neg c1.off c2.law, c2.all, a2]
    with x g x1 x2 hfe hdis
  refine g x1.1 x1.2.1 x2.off x2.two x2.phys x2.pre hfe ?_
  rw [Set.disjoint_left]
  rintro p hp ⟨hp2, hp3⟩
  rcases One.split x2.one hp hp3 with rfl | h5
  · exact x2.off' hp2
  · exact Set.disjoint_left.1 hdis h5 hp2

/-- **After a wrong landing** of the positive colour every ray with the same end has met the first ray. -/
theorem wrong_pair (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hv : v ∈ H) (hne : z ≠ v)
    (c : Side) :
    ∀ᵐ h ∂(w.unsigned K).law, Wrong (inp K w z h) → ((inp K w v h).initial c).finish = (inp K w z h).first.finish →
      ((inp K w z h).first.trace ∩ ((inp K w v h).initial c).trace ∩ half).Nonempty := by
  have hk := dual_flowing hK
  have hE := null_wrong hK w hz
  refine (ae_restrict_iff'₀ hE).1 ?_
  have p1 : ∀ᵐ h ∂wr K w z, One (dual K) pang (w.unsigned K) z h :=
    ae_restrict_of_ae (ae_one hk.1 hk.2 (steps_valid K w) hz)
  filter_upwards [wr_pair R hR hK hw hz hv hne c, p1] with h h1 h2 h3
  obtain ⟨p, hp1, hp2⟩ := Set.not_disjoint_iff.1 (h1 h3)
  obtain ⟨t, ht, rfl⟩ := hp1
  exact ⟨_, ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, hp2⟩, h2.inside ⟨t, ht, rfl⟩⟩

end IGBlueprint.Lib.N43_4Fin
