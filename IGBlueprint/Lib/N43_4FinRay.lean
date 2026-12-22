import IGBlueprint.Lib.N43_3FinInnC
import IGBlueprint.Lib.N43_2FinTal
import IGBlueprint.Lib.N43_4FinPln

/-!
# Node 43.4: rays from interior seeds, as curves

`Rep`: a point of the curve in the half-plane is a position at a live time, and the rest of the curve is the rest of the path with
the end. `ae_rep`: rays have this, and their codes are prefixes of the curve. From it `rayStep`, `polarStep`, `sameStep`, `oppStep`. No open input is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_3Fin (Whole Clk whl whl_mid whl_zero whl_one whl_cont exists_clk limit_whole limit_unique ray_inj
  ae_level_simple)

local notation "𝕀" => unitInterval

variable {k θ : ℝ} {b : Steps} {z w : ℂ} {h : HField} {c d : Curve} {q q' : Sph}

/-- The curve `c` in terms of the positions of the ray, with its end `q`. -/
structure Rep (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) (c : Curve) (q : Sph) : Prop where
  path : Path z (Xr k θ b z h) (Lv k θ b z h)
  end_mem : q ∈ frontier half
  lim : Tendsto (fun t => pt (Xr k θ b z h t)) (late (Lv k θ b z h)) (𝓝 q)
  tail : ∀ p ∈ 𝕀, c.run p ∈ half → c.run p = pt z ∨ ∃ t ∈ Lv k θ b z h, c.run p = pt (Xr k θ b z h t) ∧
    c.run '' Icc p 1 = insert q ((fun t => pt (Xr k θ b z h t)) '' (Lv k θ b z h ∩ Ici t))

theorem frontier_not {q : Sph} (hq : q ∈ frontier half) : q ∉ half := by
  rw [N17_2Far.isOpen_half.frontier_eq] at hq; exact hq.2

/-- **The ray as a curve.** -/
theorem ae_rep (hk : flowing k) (hk' : k ≤ 8 / 3) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, (∃ g q, Whole z (halfPath k θ b z h) g ∧ Rep k θ b z h (halfPath k θ b z h) q) ∧
      ∀ n, (Ray.geometry hWin z (halfRay k θ b z h) n).Prefix (halfPath k θ b z h) := by
  filter_upwards [ae_level_simple (θ := θ) hk hk' hb hz, ae_fine_half (θ := θ) hk hb hz,
    landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h h1 hf ⟨q, hq, hl⟩
  have hP := path_of_fine hf
  have hw := hf.walks
  obtain ⟨i1, i2⟩ := ray_inj hf h1
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have hhalf : ∀ t ∈ Lv k θ b z h, pt (Xr k θ b z h t) ∈ half := fun t ht => ⟨_, hP.maps ht, rfl⟩
  have hfr : ∀ y ∈ half, y ≠ q := fun y hy he => frontier_not hq (he ▸ hy)
  have hW : Whole z (halfPath k θ b z h) (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) := by
    refine ⟨?_, ?_, whl_zero, ?_, fun u hu => ?_⟩
    · have h2 := Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c)
        ⟨_, hlim⟩
      exact limit_unique h2 hlim
    · have key : ∀ u v : 𝕀, u < v → whl z (Xr k θ b z h) q φ u ≠ whl z (Xr k θ b z h) q φ v := fun u v huv he => by
        have huv' : (u : ℝ) < v := huv
        have hv0 : (0 : ℝ) < v := u.2.1.trans_lt huv'
        have hu1 : (u : ℝ) < 1 := huv'.trans_le v.2.2
        rcases u.2.1.eq_or_lt with h0 | h0
        · rw [← h0, whl_zero] at he
          rcases v.2.2.eq_or_lt with h3 | h3
          · rw [h3, whl_one] at he; exact hfr _ ⟨z, hz, rfl⟩ he
          · rw [whl_mid ⟨hv0, h3⟩] at he
            exact i2 _ (hc.maps ⟨hv0, h3⟩) (OnePoint.coe_injective he).symm
        · rw [whl_mid ⟨h0, hu1⟩] at he
          rcases v.2.2.eq_or_lt with h3 | h3
          · rw [h3, whl_one] at he; exact hfr _ (hhalf _ (hc.maps ⟨h0, hu1⟩)) he
          · rw [whl_mid ⟨hv0, h3⟩] at he
            have h4 := i1 (hc.maps ⟨h0, hu1⟩) (hc.maps ⟨hv0, h3⟩) (OnePoint.coe_injective he)
            exact huv'.ne (hc.mono.injOn ⟨h0, hu1⟩ ⟨hv0, h3⟩ h4)
      intro u v he
      rcases lt_trichotomy u v with h3 | h3 | h3
      · exact absurd he (key u v h3)
      · exact h3
      · exact absurd he.symm (key v u h3)
    · show whl z (Xr k θ b z h) q φ 1 ∈ _
      rw [whl_one]; exact hq
    · show whl z (Xr k θ b z h) q φ u ∈ _
      rcases u.2.1.eq_or_lt with h0 | h0
      · rw [← h0, whl_zero]; exact ⟨z, hz, rfl⟩
      · rw [whl_mid ⟨h0, hu⟩]; exact hhalf _ (hc.maps ⟨h0, hu⟩)
  refine ⟨⟨_, q, hW, hP, hq, lands_iff.1 hl, fun p hp hin => ?_⟩, fun n => ?_⟩
  swap
  · obtain ⟨ht, he⟩ := trk_fine hf n
    have hT : Ray.endTime (around hWin z) (halfRay k θ b z h) n ∈ Lv k θ b z h := ⟨n, le_rfl⟩
    have hE := (hc.back _ hT).1
    have hL := N4_5B.clock_pos hW.inj
    refine ⟨StrongMarkov.phr (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) (E (Ray.endTime (around hWin z) (halfRay k θ b z h) n)),
      StrongMarkov.phr_mem _ _, ?_⟩
    rw [he, N43_3Fin.crv_part hc hd hcont hT ht, hW.eq, CurveMeas.part_eq_partOf]
    have h3 := ofRaw_part hL ⟨le_rfl, zero_le_one⟩ ⟨hE.1.le, hE.2.le⟩ hE.1.le
    rwa [StrongMarkov.phr_zero hL] at h3
  set g := N43_3Fin.whole z (Xr k θ b z h) q φ hcont
  have hrun : ∀ u : 𝕀, (halfPath k θ b z h).run (N4_3Rep.Phi g u) = whl z (Xr k θ b z h) q φ u := fun u => by
    rw [hW.eq]; exact N4_5B.run_Phi hW.inj u
  have hsur : ∀ p ∈ 𝕀, ∃ u : 𝕀, (N4_3Rep.Phi g u : ℝ) = p := fun p hp => by
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj g (N4_5B.clock_pos hW.inj) ⟨p, hp⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  have hsm : StrictMono (N4_3Rep.Phi g) := (N4_3Rep.Phi_mono g).strictMono_of_injective (N4_5B.Phi_inj hW.inj)
  obtain ⟨u, rfl⟩ := hsur p hp
  rw [hrun] at hin ⊢
  rcases u.2.1.eq_or_lt with h0 | h0
  · left; rw [← h0, whl_zero]
  have hu1 : (u : ℝ) < 1 := by
    refine u.2.2.lt_of_ne fun h2 => ?_
    rw [h2, whl_one] at hin; exact frontier_not hq hin
  refine Or.inr ⟨φ u, hc.maps ⟨h0, hu1⟩, whl_mid ⟨h0, hu1⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨v, rfl⟩ := hsur r ⟨hp.1.trans hr.1, hr.2⟩
    have huv : u ≤ v := hsm.le_iff_le.1 (show N4_3Rep.Phi g u ≤ N4_3Rep.Phi g v from hr.1)
    rw [hrun]
    rcases v.2.2.eq_or_lt with h3 | h3
    · left; rw [h3, whl_one]
    · have hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_le huv, h3⟩
      right; rw [whl_mid hv]
      exact ⟨φ v, ⟨hc.maps hv, hc.mono.monotoneOn ⟨h0, hu1⟩ hv huv⟩, rfl⟩
  · rintro _ (rfl | ⟨t, ⟨ht, htu⟩, rfl⟩)
    · refine ⟨N4_3Rep.Phi g 1, ⟨N4_3Rep.Phi_mono g u.2.2, (N4_3Rep.Phi g 1).2.2⟩, ?_⟩
      rw [hrun]; exact whl_one
    · have hE := hc.back t ht
      have h4 : (u : ℝ) ≤ E t := not_lt.1 fun h5 => by
        have := (hc.gt_iff ⟨h0, hu1⟩ ht).2 h5
        exact absurd htu (not_le.2 this)
      refine ⟨N4_3Rep.Phi g ⟨E t, hE.1.1.le, hE.1.2.le⟩, ⟨N4_3Rep.Phi_mono g h4, (N4_3Rep.Phi g _).2.2⟩, ?_⟩
      rw [hrun, whl_mid hE.1, hE.2]

/-- Two rays with the same later positions, in both directions, go on together. -/
theorem Rep.joins {p r : ℝ} (h1 : Rep k θ b z h c q) (h2 : Rep k θ b w h d q')
    (hs : ∀ s ∈ Lv k θ b z h, ∀ t ∈ Lv k θ b w h, Xr k θ b z h s = Xr k θ b w h t →
      ∀ s' ∈ Lv k θ b z h, s ≤ s' → ∃ t' ∈ Lv k θ b w h, t ≤ t' ∧ Xr k θ b w h t' = Xr k θ b z h s')
    (hs' : ∀ s ∈ Lv k θ b w h, ∀ t ∈ Lv k θ b z h, Xr k θ b w h s = Xr k θ b z h t →
      ∀ s' ∈ Lv k θ b w h, s ≤ s' → ∃ t' ∈ Lv k θ b z h, t ≤ t' ∧ Xr k θ b z h t' = Xr k θ b w h s')
    (hp : p ∈ 𝕀) (hr : r ∈ 𝕀) (hpr : c.run p = d.run r) (hin : c.run p ∈ half) (hz : c.run p ≠ pt z) (hw : c.run p ≠ pt w) :
    Joins c p d r := by
  obtain ⟨s, hsL, e1, e2⟩ := (h1.tail p hp hin).resolve_left hz
  obtain ⟨t, htL, e3, e4⟩ := (h2.tail r hr (hpr ▸ hin)).resolve_left (hpr ▸ hw)
  have hst : Xr k θ b z h s = Xr k θ b w h t := OnePoint.coe_injective (e1.symm.trans (hpr.trans e3))
  have hq : q = q' := same_end h1.path h2.path hsL (hs s hsL t htL hst) htL h1.end_mem h1.lim h2.lim
  refine ⟨hpr, ?_⟩
  rw [e2, e4, hq]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s', hs1, rfl⟩
    obtain ⟨t', h5, h6, h7⟩ := hs s hsL t htL hst s' hs1.1 hs1.2
    exact ⟨t', ⟨h5, h6⟩, congrArg pt h7⟩
  · rintro _ ⟨s', hs1, rfl⟩
    obtain ⟨t', h5, h6, h7⟩ := hs' t htL s hsL hst.symm s' hs1.1 hs1.2
    exact ⟨t', ⟨h5, h6⟩, congrArg pt h7⟩

theorem rayStep : RayStep := by
  intro k θ b v hk0 hk2 hb hv
  filter_upwards [ae_rep (θ := θ) ⟨hk0, by linarith⟩ (by linarith) hb hv] with h ⟨⟨g, q, hg, _⟩, _⟩
  refine ⟨hg.simple, ?_, hg.open_sub, ?_⟩
  · show (halfPath k θ b v h).start = _
    rw [hg.eq, N4_3Rep.start_ofRaw, hg.zero]
  · show (halfPath k θ b v h).finish ∉ half
    rw [hg.eq, N4_3Rep.finish_ofRaw]; exact frontier_not hg.one

theorem polarStep : PolarStep := by
  intro k θ b v v' hk0 hk2 hb hv hv' hne
  filter_upwards [ae_rep (θ := θ) ⟨hk0, by linarith⟩ (by linarith) hb hv, half_ne (θ := θ) ⟨hk0, by linarith⟩ hb hv hne]
    with h ⟨⟨g, q, hg, hr⟩, _⟩ h1
  rintro ⟨p, hp, h2⟩
  rcases hr.tail p hp (by rw [h2]; exact ⟨v', hv', rfl⟩) with h3 | ⟨t, ht, h3, -⟩
  · exact hne (OnePoint.coe_injective (h3.symm.trans h2))
  · exact h1 t ht (OnePoint.coe_injective (h3.symm.trans h2))

theorem sameStep : SameStep := by
  intro k θ b v v' hk0 hk2 hb hv hv' hne
  have hk : flowing k := ⟨hk0, by linarith⟩
  filter_upwards [ae_rep (θ := θ) hk (by linarith) hb hv, ae_rep (θ := θ) hk (by linarith) hb hv',
    polarStep k θ b v v' hk0 hk2 hb hv hv' hne, polarStep k θ b v' v hk0 hk2 hb hv' hv hne.symm,
    half_same (θ := θ) hk hk2 hb hv hv', half_same (θ := θ) hk hk2 hb hv' hv] with h ⟨⟨_, q, _, r1⟩, _⟩ ⟨⟨_, q', _, r2⟩, _⟩ n1 n2 s1 s2
  intro _ _ p hp r hr hpr hin
  exact r1.joins r2 s2 s1 hp hr hpr hin (fun he => n2 ⟨r, hr, hpr.symm.trans he⟩) (fun he => n1 ⟨p, hp, he⟩)

theorem oppStep : OppStep := by
  intro k θ b v v' hk0 hk2 hb hv hv' hne
  have hk : flowing k := ⟨hk0, by linarith⟩
  filter_upwards [ae_rep (θ := θ) hk (by linarith) hb hv, ae_rep (θ := θ + π) hk (by linarith) hb hv',
    polarStep k θ b v v' hk0 hk2 hb hv hv' hne, polarStep k (θ + π) b v' v hk0 hk2 hb hv' hv hne.symm,
    half_opp (θ := θ) hk hk2 hb hv hv'] with h ⟨⟨_, q, _, r1⟩, _⟩ ⟨⟨_, q', _, r2⟩, _⟩ n1 n2 s1
  rw [Set.disjoint_left]
  rintro _ ⟨⟨p, hp, rfl⟩, hin⟩ ⟨r, hr, hpr⟩
  obtain ⟨s, hs, e1, -⟩ := (r1.tail p hp hin).resolve_left fun he => n2 ⟨r, hr, hpr.trans he⟩
  obtain ⟨t, ht, e2, -⟩ := (r2.tail r hr (hpr ▸ hin)).resolve_left fun he => n1 ⟨p, hp, hpr.symm.trans he⟩
  exact s1 s hs t ht (OnePoint.coe_injective (e1.symm.trans (hpr.symm.trans e2)))

end IGBlueprint.Lib.N43_4Fin
