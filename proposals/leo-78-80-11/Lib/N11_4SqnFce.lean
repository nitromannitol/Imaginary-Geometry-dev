import IGBlueprint.Lib.N11_4SqnCrs
import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.N11_4TfsPln
import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N77_4Narrow

/-! # Node 11.4, the two strands lie on one face: the face and its chart

`track`: two charts which agree near a boundary point follow its line in the same direction (`N11_4Tfs.keep`). `See`: a bank in the chart `φ`; `face_of`: `Face`
from two banks in a chart, the one running against the line, the other along it. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Tfs (keep real_cl real_off zero_off zero_cl half_fin)

theorem real_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem trans_real (x₀ x : ℝ) : translate x₀ (realPt x) = realPt (x₀ + x) := by
  show pt ((x : ℂ) + (x₀ : ℂ)) = pt ((x₀ + x : ℝ) : ℂ)
  congr 1; push_cast; ring

/-- **Two charts of overlapping domains run along a common piece of the boundary in the same direction.** -/
theorem track {f φ : SphereMap} {O U : Region} (hf : Extended f half O) (hO : O ⊆ half) (hφ : Extended φ half U) (hU : U ⊆ half) {x₀ : ℝ}
    (hp : f pole ≠ φ (realPt x₀)) (hin : ∀ᶠ z in 𝓝[half] (realPt x₀), φ z ∈ O) {J : Set ℝ} (hJ : J ∈ 𝓝 x₀) (hoff : ∀ x ∈ J, φ (realPt x) ∉ O)
    (hinj : InjOn (fun x => φ (realPt x)) J) :
    ∃ (u v : ℝ) (ξ : ℝ → ℝ), u < v ∧ StrictMonoOn ξ (Ioo u v) ∧ ∀ y ∈ Ioo u v, ξ y ∈ J ∧ f (realPt y) = φ (realPt (ξ y)) := by
  have mt := N16_1Fin.mob_translate x₀
  have e0 : translate x₀ (pt 0) = realPt x₀ := by
    have := trans_real x₀ 0
    rwa [add_zero, show realPt 0 = pt 0 by simp [realPt]] at this
  have hin' : ∀ᶠ z in 𝓝[half] (pt 0), (φ ∘ translate x₀) z ∈ O := by
    have h1 : Tendsto (translate (x₀ : ℂ)) (𝓝[half] (pt 0)) (𝓝[half] (realPt x₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨(mt.cont.tendsto' _ _ e0).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with z hz using mt.half.mapsTo hz⟩
    exact h1.eventually hin
  have hJ' : ∀ᶠ x : ℝ in 𝓝 0, x₀ + x ∈ J := by
    have : Tendsto (fun x : ℝ => x₀ + x) (𝓝 0) (𝓝 x₀) := by
      have h : Continuous fun x : ℝ => x₀ + x := by fun_prop
      simpa using h.tendsto 0
    exact this hJ
  obtain ⟨y₀, -, δ, hδ, h, h0, hc, he, hs⟩ := keep hf hO (mt.pre hφ) hU (by show f pole ≠ φ (translate x₀ (pt 0)); rwa [e0]) hin' (by
    filter_upwards [hJ'] with x hx
    show φ (translate x₀ (realPt x)) ∉ O
    rw [trans_real]; exact hoff _ hx)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hJ'
  obtain ⟨e, e1, e2⟩ : ∃ e > 0, Icc (-e) e ⊆ Metric.ball (0 : ℝ) ε ∩ Ioo (-δ) δ := by
    refine ⟨min ε δ / 2, by positivity, fun x hx => ?_⟩
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have h3 : 0 < min ε δ := lt_min hε hδ
    refine ⟨?_, by constructor <;> linarith [hx.1, hx.2]⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have he' : ∀ x ∈ Icc (-e) e, f (realPt (h x)) = φ (realPt (x₀ + x)) := fun x hx => by
    rw [he x (e2 hx).2]; show φ (translate x₀ (realPt x)) = _; rw [trans_real]
  have hi : InjOn h (Icc (-e) e) := fun x hx y hy hxy => by
    have h1 := hinj (hb x (e2 hx).1) (hb y (e2 hy).1) (by show φ _ = φ _; rw [← he' x hx, ← he' y hy, hxy])
    linarith
  have m0 : (0 : ℝ) ∈ Icc (-e) e := ⟨by linarith, e1.le⟩
  have me : e ∈ Icc (-e) e := ⟨by linarith, le_rfl⟩
  have hc' := hc.mono fun x hx => (e2 hx).2
  have hm : StrictMonoOn h (Icc (-e) e) := by
    rcases hc'.strictMonoOn_of_injOn_Icc' (by linarith) hi with k | k
    · exact k
    · have h1 := k m0 me e1
      have h2 := (hs e (e2 me).2).1 e1
      rw [h0] at h1
      exact absurd h1 (not_lt.2 h2.le)
  have sur : ∀ y ∈ Ioo (h (-e)) (h e), ∃ x ∈ Ioo (-e) e, h x = y := fun y hy => intermediate_value_Ioo (by linarith) hc' hy
  choose! g g1 g2 using sur
  refine ⟨h (-e), h e, fun y => x₀ + g y, hm ⟨le_rfl, by linarith⟩ me (by linarith), fun y hy y' hy' hlt => ?_, fun y hy => ?_⟩
  · have := (hm.lt_iff_lt (Ioo_subset_Icc_self (g1 y hy)) (Ioo_subset_Icc_self (g1 y' hy'))).1 (by rw [g2 y hy, g2 y' hy']; exact hlt)
    show x₀ + g y < x₀ + g y'
    linarith
  · have h1 := Ioo_subset_Icc_self (g1 y hy)
    exact ⟨hb _ (e2 h1).1, by rw [← he' _ h1, g2 y hy]⟩

/-- **The bank `c` in the chart `φ`** from the time `s₁` on: `up` along the line, else against it. -/
structure See (φ : SphereMap) (c : Curve) (up : Bool) (s₁ : ℝ) (ρ : ℝ → ℝ) : Prop where
  mem : s₁ ∈ Ico (0 : ℝ) 1
  cont : ContinuousOn ρ (Icc s₁ 1)
  mono : if up then StrictMonoOn ρ (Icc s₁ 1) else StrictAntiOn ρ (Icc s₁ 1)
  eq : ∀ s ∈ Icc s₁ 1, φ (realPt (ρ s)) = c.run s

namespace See
variable {φ : SphereMap} {c : Curve} {up : Bool} {s₁ : ℝ} {ρ : ℝ → ℝ} (P : See φ c up s₁ ρ)
include P

theorem sub : Icc s₁ 1 ⊆ Icc 0 1 := Icc_subset_Icc P.mem.1 le_rfl

theorem inj : InjOn ρ (Icc s₁ 1) := by
  have := P.mono
  cases up
  · exact StrictAntiOn.injOn this
  · exact StrictMonoOn.injOn this

theorem ray {N C : Set Sph} (hs : c.Simple) (hN : c.run s₁ ∈ N) (hC : c.finish ∈ C) : Ray φ N C c.run (fun s => realPt (ρ s)) s₁ where
  lt := P.mem.2
  cc := (N11_3Fin.run_cont c).mono P.sub
  ci := hs.mono P.sub
  lc := real_cont.comp_continuousOn P.cont
  lh := fun _ _ => real_cl _
  eq := P.eq
  inN := hN
  inC := hC

/-- Near a time of a strand the line shows the strand. -/
theorem nhds {s p r : ℝ} (hs : s₁ ≤ s) (hr : r ≤ 1) (hp : p ∈ Ioo s r) : ρ '' Ioo s r ∈ 𝓝 (ρ p) := by
  obtain ⟨a, a1, a2⟩ := exists_between hp.1
  obtain ⟨b, b1, b2⟩ := exists_between hp.2
  have hI : Icc a b ⊆ Ioo s r := fun x hx => ⟨a1.trans_le hx.1, hx.2.trans_lt b2⟩
  have hJ : Icc a b ⊆ Icc s₁ 1 := fun x hx => ⟨hs.trans (hI hx).1.le, (hI hx).2.le.trans hr⟩
  have hab : a ≤ b := (a2.trans b1).le
  have ma : a ∈ Icc s₁ 1 := hJ ⟨le_rfl, hab⟩
  have mb : b ∈ Icc s₁ 1 := hJ ⟨hab, le_rfl⟩
  have mp : p ∈ Icc s₁ 1 := hJ ⟨a2.le, b1.le⟩
  have := P.mono
  cases up
  · have this : StrictAntiOn ρ (Icc s₁ 1) := this
    exact mem_of_superset (Icc_mem_nhds (this mp mb b1) (this ma mp a2)) ((intermediate_value_Icc' hab (P.cont.mono hJ)).trans (image_mono hI))
  · have this : StrictMonoOn ρ (Icc s₁ 1) := this
    exact mem_of_superset (Icc_mem_nhds (this ma mp a2) (this mp mb b1)) ((intermediate_value_Icc hab (P.cont.mono hJ)).trans (image_mono hI))

/-- **The bank in a chart of the face.** -/
theorem seen {f : SphereMap} {O U : Region} (hf : Extended f half O) (hO : O ⊆ half) (hφ : Extended φ half U) (hU : U ⊆ half) (hc : c.Simple) {s p r : ℝ}
    (hs : s₁ ≤ s) (hr : r ≤ 1) (hp : p ∈ Ioo s r) (hn : f pole ≠ c.run p) (hin : ∀ᶠ z in 𝓝[half] (realPt (ρ p)), φ z ∈ O) (hoff : ∀ v ∈ Ioo s r, c.run v ∉ O) :
    ∃ (u v : ℝ) (α : ℝ → ℝ), u < v ∧ (if up then StrictMonoOn α (Ioo u v) else StrictAntiOn α (Ioo u v)) ∧ MapsTo α (Ioo u v) (Ioo s r) ∧
      ∀ y ∈ Ioo u v, f (realPt y) = c.run (α y) := by
  have hI : Ioo s r ⊆ Icc s₁ 1 := fun x hx => ⟨hs.trans hx.1.le, hx.2.le.trans hr⟩
  obtain ⟨u, v, ξ, h1, h2, h3⟩ := track (x₀ := ρ p) hf hO hφ hU (by rw [P.eq p (hI hp)]; exact hn) hin (P.nhds hs hr hp)
    (by rintro _ ⟨w, hw, rfl⟩; rw [P.eq w (hI hw)]; exact hoff w hw)
    (by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ e
      have e : φ (realPt (ρ w)) = φ (realPt (ρ w')) := e
      rw [P.eq w (hI hw), P.eq w' (hI hw')] at e
      rw [hc (P.sub (hI hw)) (P.sub (hI hw')) e])
  have ex : ∀ y ∈ Ioo u v, ∃ w ∈ Ioo s r, ρ w = ξ y := fun y hy => (h3 y hy).1
  choose! α a1 a2 using ex
  refine ⟨u, v, α, h1, ?_, a1, fun y hy => by rw [(h3 y hy).2, ← a2 y hy, P.eq _ (hI (a1 y hy))]⟩
  have key : ∀ y ∈ Ioo u v, ∀ y' ∈ Ioo u v, y < y' → ρ (α y) < ρ (α y') := fun y hy y' hy' h => by rw [a2 y hy, a2 y' hy']; exact h2 hy hy' h
  have := P.mono
  cases up
  · have this : StrictAntiOn ρ (Icc s₁ 1) := this
    exact fun y hy y' hy' h => (this.lt_iff_gt (hI (a1 y hy)) (hI (a1 y' hy'))).1 (key y hy y' hy' h)
  · have this : StrictMonoOn ρ (Icc s₁ 1) := this
    exact fun y hy y' hy' h => (this.lt_iff_lt (hI (a1 y hy)) (hI (a1 y' hy'))).1 (key y hy y' hy' h)

end See

/-- The cut of the sphere is a good continuum. -/
theorem cut_good {N C : Set Sph} {a b : Curve} (hP : Pair N C) (ha : Arc N C a) (hb : Arc N C b) :
    IsClosed (cutOf N C a b) ∧ IsConnected (cutOf N C a b) ∧ (cutOf N C a b).Nontrivial ∧ SphereRiemann.LocConn (cutOf N C a b) := by
  have cc : ∀ c : Curve, IsClosed c.trace ∧ IsPreconnected c.trace ∧ SphereRiemann.LocConn c.trace := fun c =>
    ⟨(isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont c)).isClosed, isPreconnected_Icc.image _ (N11_3Fin.run_cont c), N77_4Narrow.locConn_image (N11_3Fin.run_cont c)⟩
  obtain ⟨p, p1, p2⟩ := hP.nLine
  obtain ⟨q, q1, q2⟩ := hP.cLine
  have st : ∀ c : Curve, c.start ∈ c.trace := fun c => ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h0 : pt 0 ∈ (halfᶜ : Set Sph) := zero_off
  have h1 : IsClosed (halfᶜ ∪ N ∪ C) := (N15_3Acc.isClosed_compl_half.union hP.nClosed).union hP.cClosed
  have h2 : IsPreconnected (halfᶜ ∪ N ∪ C) := (N15_3Acc.isConnected_compl_half.isPreconnected.union p p2 p1 hP.nConn).union q (Or.inl q2) q1 hP.cConn
  have h3 : SphereRiemann.LocConn (halfᶜ ∪ N ∪ C) :=
    HydroTrack.locConn_union (N15_3Acc.isClosed_compl_half.union hP.nClosed) hP.cClosed
      (HydroTrack.locConn_union N15_3Acc.isClosed_compl_half hP.nClosed N15_3Acc.locConn_compl_half hP.nLoc) hP.cLoc
  have h4 := h1.union (cc a).1
  refine ⟨h4.union (cc b).1, ⟨⟨_, Or.inl (Or.inl (Or.inl (Or.inl h0)))⟩, ?_⟩, ?_, ?_⟩
  · exact (h2.union a.start (Or.inl (Or.inr ha.start)) (st a) (cc a).2.1).union b.start (Or.inl (Or.inl (Or.inr hb.start))) (st b) (cc b).2.1
  · exact ⟨pt 0, Or.inl (Or.inl (Or.inl (Or.inl h0))), pole, Or.inl (Or.inl (Or.inl (Or.inl N15_3Acc.pole_mem_compl_half))), OnePoint.coe_ne_infty _⟩
  · exact HydroTrack.locConn_union h4 (cc b).1 (HydroTrack.locConn_union h1 (cc a).1 h3 (cc a).2.2) (cc b).2.2

/-- **A face from two banks in a chart.** -/
theorem face_of {φ : SphereMap} {U : Region} {N C M D : Set Sph} {a b : Curve} {s₁ s₂ : ℝ} {ρ τ : ℝ → ℝ} (hφ : Extended φ half U) (hU : U ⊆ half)
    (hP : Pair N C) (ha : Arc N C a) (hb : Arc N C b) (hm : a.trace ∩ b.trace ⊆ C) (hoff : ∀ p ∈ U, p ∈ a.trace ∪ b.trace → p ∈ N ∪ C)
    (P : See φ a false s₁ ρ) (Q : See φ b true s₂ τ) (aN : a.run s₁ ∈ N) (bN : b.run s₂ ∈ N)
    (Mc : IsPreconnected M) (Mh : M ⊆ closure half) (MN : ∀ p ∈ M, φ p ∈ N) (Ma : realPt (ρ s₁) ∈ M) (Mb : realPt (τ s₂) ∈ M)
    (Dc : IsPreconnected D) (Dh : D ⊆ closure half) (DC : ∀ p ∈ D, φ p ∈ C) (Da : realPt (ρ 1) ∈ D) (Db : realPt (τ 1) ∈ D) : Face N C a b := by
  obtain ⟨s, r, p, s', r', q, A, B, Z, z1, z2, z3, z4, z5⟩ := crossing hφ.2 hP.nClosed hP.cClosed hP.disj (P.ray ha.simple aN ha.finish) (Q.ray hb.simple bN hb.finish)
    (fun s hs t ht e => hm ⟨⟨s, P.sub hs, rfl⟩, ⟨t, Q.sub ht, e.symm⟩⟩) Mc Mh MN Ma Mb Dc Dh DC Da Db
  refine ⟨ha, hb, hm, ?_⟩
  have sA : ∀ v ∈ Ioo s r, v ∈ Icc s₁ 1 := fun v hv => ⟨A.lo.trans hv.1.le, hv.2.le.trans A.hi⟩
  have sB : ∀ v ∈ Ioo s' r', v ∈ Icc s₂ 1 := fun v hv => ⟨B.lo.trans hv.1.le, hv.2.le.trans B.hi⟩
  obtain ⟨g1, g2, g3, g4⟩ := cut_good hP ha hb
  have := ne_bot (real_cl (ρ p))
  obtain ⟨z₀, hz₀⟩ := Filter.nonempty_of_mem z4
  have hZ : φ '' Z ⊆ (cutOf N C a b)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ k
    have hzU : φ z ∈ U := hφ.1.2.2.1.mapsTo (z2 hz)
    rcases k with (((k | k) | k) | k) | k
    · exact k (hU hzU)
    · exact z3 z hz (Or.inl k)
    · exact z3 z hz (Or.inr k)
    · exact z3 z hz (hoff _ hzU (Or.inl k))
    · exact z3 z hz (hoff _ hzU (Or.inr k))
  set O := connectedComponentIn (cutOf N C a b)ᶜ (φ z₀) with hO
  have hZO : φ '' Z ⊆ O := (z1.image _ (hφ.2.mono (z2.trans subset_closure))).subset_connectedComponentIn ⟨z₀, hz₀, rfl⟩ hZ
  have Oc : IsComp (cutOf N C a b)ᶜ O := ⟨φ z₀, hZ ⟨z₀, hz₀, rfl⟩, rfl⟩
  have Ooff : ∀ x ∈ O, x ∉ cutOf N C a b := fun x hx => connectedComponentIn_subset _ _ hx
  have Oh : O ⊆ half := fun x hx => by_contra fun k => Ooff x hx (Or.inl (Or.inl (Or.inl (Or.inl k))))
  have aO : ∀ v ∈ Icc (0 : ℝ) 1, a.run v ∉ O := fun v hv k => Ooff _ k (Or.inl (Or.inr ⟨v, hv, rfl⟩))
  have bO : ∀ v ∈ Icc (0 : ℝ) 1, b.run v ∉ O := fun v hv k => Ooff _ k (Or.inr ⟨v, hv, rfl⟩)
  have cl : ∀ x : ℝ, Z ∈ 𝓝[half] (realPt x) → φ (realPt x) ∈ closure O := fun x hx => by
    have := ne_bot (real_cl x)
    have h1 : Tendsto φ (𝓝[half] (realPt x)) (𝓝 (φ (realPt x))) := (hφ.2 _ (real_cl x)).mono subset_closure
    exact mem_closure_of_tendsto h1 (mem_of_superset hx fun z hz => hZO ⟨z, hz, rfl⟩)
  -- another point of the strand of `a`, for infinity
  obtain ⟨p₁, h1, h2, h3⟩ : ∃ p₁ ∈ Ioo s r, p₁ ≠ p ∧ Z ∈ 𝓝[half] (realPt (ρ p₁)) := by
    have e1 : ∀ᶠ x in 𝓝 (realPt (ρ p)), Z ∈ 𝓝[half] x := by
      filter_upwards [eventually_eventually_nhds.2 (mem_nhdsWithin_iff_eventually.1 z4)] with y hy using mem_nhdsWithin_iff_eventually.2 hy
    have cp : ContinuousAt (fun v => realPt (ρ v)) p := real_cont.continuousAt.comp
      (P.cont.continuousAt (Icc_mem_nhds (A.lo.trans_lt A.mem.1) (A.mem.2.trans_le A.hi)))
    have e2 : ∀ᶠ v in 𝓝[>] p, v ∈ Ioo s r ∧ Z ∈ 𝓝[half] (realPt (ρ v)) :=
      nhdsWithin_le_nhds ((Ioo_mem_nhds A.mem.1 A.mem.2 : Ioo s r ∈ 𝓝 p) |> fun h => Filter.inter_mem h (cp.eventually e1))
    obtain ⟨v, ⟨v1, v2⟩, v3⟩ := (e2.and self_mem_nhdsWithin).exists
    exact ⟨v, v1, (show p < v from v3).ne', v2⟩
  have ab : ∀ v ∈ Ioo s r, ∀ w ∈ Icc (0 : ℝ) 1, a.run v ≠ b.run w := fun v hv w hw e =>
    A.off v hv (Or.inr (hm ⟨⟨v, P.sub (sA v hv), rfl⟩, ⟨w, hw, e.symm⟩⟩))
  have qI := Q.sub (sB q B.mem)
  obtain ⟨f, f1, f2, f3⟩ := N77_3Fin.exists_chordChart g1.isCompact g2 g3 g4 Oc (a := b.run q) (b := a.run p₁)
    ⟨Q.eq q (sB q B.mem) ▸ cl _ z5, bO q qI⟩ ⟨P.eq p₁ (sA p₁ h1) ▸ cl _ h3, aO p₁ (P.sub (sA p₁ h1))⟩ (ab p₁ h1 q qI).symm
  obtain ⟨u, v, α, u1, u2, u3, u4⟩ := P.seen f1 Oh hφ hU ha.simple A.lo A.hi A.mem
    (by rw [f3]; exact fun e => h2 (ha.simple (P.sub (sA p₁ h1)) (P.sub (sA p A.mem)) e))
    (mem_of_superset z4 fun z hz => hZO ⟨z, hz, rfl⟩) fun v hv => aO v (P.sub (sA v hv))
  obtain ⟨u', v', β, v1, v2, v3, v4⟩ := Q.seen f1 Oh hφ hU hb.simple B.lo B.hi B.mem (by rw [f3]; exact ab p₁ h1 q qI)
    (mem_of_superset z5 fun z hz => hZO ⟨z, hz, rfl⟩) fun v hv => bO v (Q.sub (sB v hv))
  exact ⟨O, Oc, f, s, r, s', r', u, v, u', v', α, β, f1, ⟨P.mem.1.trans A.lo, A.mem.1.trans A.mem.2, A.hi, A.inN, A.inC, A.off⟩,
    ⟨Q.mem.1.trans B.lo, B.mem.1.trans B.mem.2, B.hi, B.inN, B.inC, B.off⟩, u1, v1, u2, u3, u4, v2, v3, v4⟩

end IGBlueprint.Lib.N11_4Sqn
