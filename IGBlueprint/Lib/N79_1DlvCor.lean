import IGBlueprint.Lib.N79_1DlvLft
import IGBlueprint.Lib.N79_1RulMovOne

/-!
# Node 79.1, line 2 of a grown cut: equal pieces, equal lines

`same_of_pieces`: `H` is the rest of the landed line `GI` of `I`, seen in `J`, and `G` is a landed line of `J`. If both stay in the closed gap of line 1 of `J`, and in
every complete disk and after the entrance of the last disk they are read as the same curve, then `H = G`. This is `PassStep` for `J`. No probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint N79_1Rul
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Lib.N79_1Dln (Up run_cont)
open IGBlueprint.Lib.N79_1RulMov (first_eq i0 i1 Walk lane first_part piece_part)
open IGBlueprint.Lib.N60_4Fin (part_all join_adj part_start part_finish part_tr)

variable {I J : AnnularCut} {A C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

/-- The conclusion of `PassStep` for one held line and one last disk. -/
def Pass (I : AnnularCut) (A : Curve) (D₀ : Chamber) : Prop := pole ∉ closure D₀.U ∧ D₀.enter ∉ I.oneEdge ∧
  (∃ ρ < I.modulus, ∀ L, Walk I A true L → (∃ z : ℂ, L.finish = pt z ∧ ρ < z.re) →
    D₀.enter ∈ L.trace ∧
    (∀ D ∈ complete I A true, D.enter ∈ L.trace ∧ D.leave ∈ L.trace ∧ D.first L < D.last L ∧ D.last L ≤ D₀.first L) ∧
    ∀ D ∈ complete I A true, ∀ C ∈ complete I A true, D ≠ C → D.prior C L ∨ C.prior D L) ∧
  ∀ L M, Walk I A true L → Walk I A true M → L.finish = D₀.enter → M.finish = D₀.enter →
    (∀ D ∈ complete I A true, D.piece L = D.piece M) → L = M

/-- A landed curve in the closed gap of line 1. -/
structure Landed (J : AnnularCut) (C X : Curve) : Prop where
  simple : X.Simple
  start : X.start = J.start true
  finish : X.finish ∈ J.oneEdge
  first : X.firstTime J.oneEdge = 1
  lid : X.trace ⊆ lid J
  gap : X.trace ⊆ closure (pt '' J.gap C true)

theorem Landed.off {X : Curve} (h : Landed J C X) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : X.run t ∉ J.oneEdge := fun hm => by
  have := N15_3G1Cut.firstTime_le (⟨ht.1, ht.2.le⟩ : t ∈ Icc (0 : ℝ) 1) hm
  rw [h.first] at this
  exact absurd ht.2 (not_lt.2 this)

theorem Landed.walk {X : Curve} (h : Landed J C X) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) : Walk J C true (X.part 0 c) := by
  refine ⟨N4_5B.simple_part h.simple le_rfl hc.1 hc.2.le, (part_start X 0 c).trans h.start, ?_⟩
  rw [part_tr X le_rfl hc.1.le hc.2.le]
  rintro _ ⟨t, ht, rfl⟩
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hc.2.le⟩
  exact ⟨h.gap ⟨t, ht1, rfl⟩, (h.lid ⟨t, ht1, rfl⟩).resolve_right (h.off ⟨ht.1, ht.2.trans_lt hc.2⟩)⟩

/-- A landed curve comes near the outer edge before it lands. -/
theorem Landed.near {X : Curve} (h : Landed J C X) {ρ : ℝ} (hρ : ρ < J.modulus) : ∃ c ∈ Ioo (0 : ℝ) 1, ∃ z : ℂ, X.run c = pt z ∧ ρ < z.re := by
  have hO : IsOpen (pt '' {z : ℂ | ρ < z.re}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
  have h1 : X.run 1 ∈ pt '' {z : ℂ | ρ < z.re} := by
    obtain ⟨z, hz, e⟩ := h.finish
    have hz' : z.re = J.modulus := hz
    exact ⟨z, by show ρ < z.re; rw [hz']; exact hρ, e⟩
  have h2 : ∀ᶠ c in 𝓝[<] (1 : ℝ), X.run c ∈ pt '' {z : ℂ | ρ < z.re} :=
    ((run_cont X).tendsto 1).mono_left nhdsWithin_le_nhds (hO.mem_nhds h1)
  obtain ⟨c, ⟨z, hz, e⟩, hc⟩ := (h2.and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  exact ⟨c, hc, z, e.symm, hz⟩

/-- A landed curve visits the disks as `PassStep` says. -/
theorem Landed.visits {X : Curve} (h : Landed J C X) {D₀ : Chamber} (P : Pass J C D₀) : D₀.enter ∈ X.trace ∧
    ∀ D ∈ complete J C true, D.enter ∈ X.trace ∧ D.leave ∈ X.trace ∧ D.first X < D.last X ∧ D.last X ≤ D₀.first X := by
  obtain ⟨-, -, ⟨ρ, hρ, h3⟩, -⟩ := P
  obtain ⟨c, hc, z, hz, hzr⟩ := h.near hρ
  obtain ⟨k1, k2, -⟩ := h3 _ (h.walk hc) ⟨z, (part_finish X 0 c).trans hz, hzr⟩
  have hc' : c ∈ Ioc (0 : ℝ) 1 := ⟨hc.1, hc.2.le⟩
  have sub : (X.part 0 c).trace ⊆ X.trace := by
    rw [part_tr X le_rfl hc.1.le hc.2.le]; exact image_mono (Icc_subset_Icc_right hc.2.le)
  refine ⟨sub k1, fun D hD => ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := k2 D hD
  refine ⟨sub m1, sub m2, ?_, ?_⟩
  · show X.firstTime {D.enter} < X.firstTime {D.leave}
    rw [first_part h.simple hc' rfl m1, first_part h.simple hc' rfl m2]
    exact mul_lt_mul_of_pos_left m3 hc.1
  · show X.firstTime {D.leave} ≤ X.firstTime {D₀.enter}
    rw [first_part h.simple hc' rfl m2, first_part h.simple hc' rfl k1]
    exact mul_le_mul_of_nonneg_left m4 hc.1.le

/-- The clock of a piece. -/
theorem part_clock {X : Curve} (hX : X.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧ SurjOn φ (Icc 0 1) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (X.part a b).run (φ u) = X.run (a + (b - a) * u) := by
  have Fc : ContinuousOn (fun s => X.run (a + (b - a) * s)) (Icc 0 1) := ((run_cont X).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked Fc
  have d := sub_pos.2 hab
  have am : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine ⟨φ, hφ.strict fun u v hu huv hv => ⟨v, right_mem_Icc.2 huv.le, fun h => ?_⟩, hφ.maps, hφ.surj, hφ.run⟩
  have := hX (am v ⟨hu.trans huv.le, hv⟩) (am u ⟨hu, huv.le.trans hv⟩) h
  exact huv.ne' (mul_left_cancel₀ d.ne' (add_left_cancel this))

theorem part_inj {X : Curve} (hX : X.Simple) {f : SphereMap} (hi : InjOn (fun t => f (X.run t)) (Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : InjOn (fun t => f ((X.part a b).run t)) (Icc 0 1) := by
  obtain ⟨φ, -, -, h3, h4⟩ := part_clock hX ha hab hb
  have d := sub_pos.2 hab
  have am : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  intro r hr r' hr' e
  obtain ⟨u, hu, rfl⟩ := h3 hr
  obtain ⟨u', hu', rfl⟩ := h3 hr'
  have e' : f ((X.part a b).run (φ u)) = f ((X.part a b).run (φ u')) := e
  rw [h4 u hu, h4 u' hu'] at e'
  have := hi (am u hu) (am u' hu') e'
  rw [mul_left_cancel₀ d.ne' (add_left_cancel this)]

theorem part_thin {X : Curve} (hX : X.Simple) {S : Set Sph} (thin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, X.run r ∉ S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, (X.part a b).run r ∉ S := by
  obtain ⟨φ, h1, -, h3, h4⟩ := part_clock hX ha hab hb
  have d := sub_pos.2 hab
  intro u v hu huv hv
  obtain ⟨x, hx, rfl⟩ := h3 (⟨hu, huv.le.trans hv⟩ : u ∈ Icc (0 : ℝ) 1)
  obtain ⟨y, hy, rfl⟩ := h3 (⟨hu.trans huv.le, hv⟩ : v ∈ Icc (0 : ℝ) 1)
  have hxy : x < y := (h1.lt_iff_lt hx hy).1 huv
  obtain ⟨r, hr, hr'⟩ := thin (a + (b - a) * x) (a + (b - a) * y) (by nlinarith [hx.1]) (by nlinarith) (by nlinarith [hy.2])
  have hs : (r - a) / (b - a) ∈ Ioo x y := ⟨(lt_div_iff₀ d).2 (by linarith [hr.1]), (div_lt_iff₀ d).2 (by linarith [hr.2])⟩
  have hs1 : (r - a) / (b - a) ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩
  refine ⟨φ ((r - a) / (b - a)), ⟨h1 hx hs1 hs.1, h1 hs1 hy hs.2⟩, ?_⟩
  rw [h4 _ hs1, mul_div_cancel₀ _ d.ne', add_sub_cancel]
  exact hr'

theorem part_lid {X : Curve} {S : Set Sph} (h : X.trace ⊆ S) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (X.part a b).trace ⊆ S := by
  rw [part_tr X ha hab hb]; exact (image_mono (Icc_subset_Icc ha hb)).trans h

/-- **Equal pieces, equal lines.** -/
theorem same_of_pieces (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {H G GI : Curve} {θ : ℝ → ℝ} {T₀ : ℝ} (LH : Landed J C H) (LG : Landed J C G)
    (hi : InjOn (fun t => read Φc (H.run t)) (Icc 0 1)) (thin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, G.run r ∉ J.base)
    (GIs : GI.Simple) (hT : 0 ≤ T₀) (hθ : Up θ T₀ 1) (e : ∀ u ∈ Icc (0 : ℝ) 1, read Φc (H.run u) = GI.run (θ u))
    {D₀ : Chamber} (P : Pass J C D₀)
    (pieces : ∀ D ∈ complete J C true, (image Φc D).piece GI = (D.piece G).map (read Φc))
    (last : GI.after (GI.through {(image Φc D₀).enter}) = (G.after (G.through {D₀.enter})).map (read Φc)) : H = G := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨vH0, vH⟩ := LH.visits P
  obtain ⟨vG0, vG⟩ := LG.visits P
  have tI : ∀ u ∈ Icc (0 : ℝ) 1, θ u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hT.trans (hθ.maps hu).1, (hθ.maps hu).2⟩
  have θs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → θ u < θ v := fun u hu v hv h =>
    lt_of_le_of_ne (hθ.mono hu hv h.le) fun h' => h.ne (hi hu hv (by show read Φc _ = read Φc _; rw [e u hu, e v hv, h']))
  -- times in `H` and in `GI`
  have time : ∀ x ∈ H.trace, H.firstTime {x} ∈ Icc (0 : ℝ) 1 ∧ H.run (H.firstTime {x}) = x ∧ GI.firstTime {read Φc x} = θ (H.firstTime {x}) := fun x hx => by
    obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hx
    refine ⟨h1, h2, ?_⟩
    have h3 := first_eq GIs (tI _ h1)
    rwa [← e _ h1, h2] at h3
  have hp : ∀ D ∈ complete J C true, D.piece H = D.piece G := fun D hD => by
    obtain ⟨a1, a2, a3, -⟩ := vH D hD
    obtain ⟨b1, b2, b3, -⟩ := vG D hD
    obtain ⟨t1, -, t3⟩ := time _ a1
    obtain ⟨s1, -, s3⟩ := time _ a2
    have u1 := (N17_2Step.firstTime_spec b1).1
    have u2 := (N17_2Step.firstTime_spec b2).1
    refine lift_eq g hc (part_lid LH.lid t1.1 a3.le s1.2) (part_lid LG.lid u1.1 b3.le u2.2) (part_inj LH.simple hi t1.1 a3 s1.2)
      (part_thin LG.simple thin u1.1 b3 u2.2) (N4_5B.simple_part LG.simple u1.1 b3 u2.2) ?_
    rw [← pieces D hD]
    show (H.part (H.firstTime {D.enter}) (H.firstTime {D.leave})).map (read Φc) = GI.part (GI.firstTime {read Φc D.enter}) (GI.firstTime {read Φc D.leave})
    rw [t3, s3]
    exact part_read hc mJ LH.lid hθ e t1.1 a3.le s1.2 (θs _ t1 _ s1 a3)
  -- up to the entrance of the last disk
  have cut : ∀ {X : Curve}, Landed J C X → D₀.enter ∈ X.trace → D₀.enter ≠ J.start true → X.firstTime {D₀.enter} ∈ Ioo (0 : ℝ) 1 := fun {X} LX hx hne => by
    obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hx
    refine ⟨lt_of_le_of_ne h1.1 fun h => hne ?_, lt_of_le_of_ne h1.2 fun h => P.2.1 ?_⟩
    · rw [← LX.start, ← (h2 : X.run _ = _), ← h]; rfl
    · rw [← (h2 : X.run _ = _), h]; exact LX.finish
  have stop : ∀ {X : Curve}, D₀.enter ∈ X.trace → (X.through {D₀.enter}).finish = D₀.enter := fun {X} hx =>
    (part_finish X 0 _).trans (N17_2Step.firstTime_spec hx).2
  have front : H.through {D₀.enter} = G.through {D₀.enter} := by
    by_cases hst : D₀.enter = J.start true
    · have h0 : ∀ {X : Curve}, Landed J C X → X.through {D₀.enter} = Curve.ofFun fun _ => D₀.enter := fun {X} LX => by
        have h1 : X.run 0 = D₀.enter := LX.start.trans hst.symm
        have h2 : X.firstTime {D₀.enter} = 0 := h1 ▸ first_eq LX.simple i0
        show X.part 0 (X.firstTime {D₀.enter}) = _
        rw [h2]
        refine N1_2.ofFun_congr fun s _ => ?_
        rw [sub_self, zero_mul, add_zero, h1]
      rw [h0 LH, h0 LG]
    · have cH := cut LH vH0 hst
      have cG := cut LG vG0 hst
      refine P.2.2.2 _ _ (LH.walk cH) (LG.walk cG) (stop vH0) (stop vG0) fun D hD => ?_
      have pc : ∀ {X : Curve}, Landed J C X → X.firstTime {D₀.enter} ∈ Ioo (0 : ℝ) 1 → (D.enter ∈ X.trace ∧ D.leave ∈ X.trace ∧ D.first X < D.last X ∧ D.last X ≤ D₀.first X) →
          D.piece (X.part 0 (X.firstTime {D₀.enter})) = D.piece X := fun {X} LX hX ⟨m1, m2, m3, m4⟩ => by
        obtain ⟨n1, n1'⟩ := N17_2Step.firstTime_spec m1
        obtain ⟨n2, n2'⟩ := N17_2Step.firstTime_spec m2
        refine piece_part LX.simple ⟨hX.1, hX.2.le⟩ rfl ?_ ?_ <;> rw [part_tr X le_rfl hX.1.le hX.2.le]
        · exact ⟨_, ⟨n1.1, m3.le.trans m4⟩, n1'⟩
        · exact ⟨_, ⟨n2.1, m4⟩, n2'⟩
      show D.piece (H.part 0 (H.firstTime {D₀.enter})) = D.piece (G.part 0 (G.firstTime {D₀.enter}))
      rw [pc LH cH (vH D hD), pc LG cG (vG D hD), hp D hD]
  -- the rest
  have lt1 : ∀ {X : Curve}, Landed J C X → D₀.enter ∈ X.trace → X.firstTime {D₀.enter} ∈ Ico (0 : ℝ) 1 := fun {X} LX hx => by
    obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hx
    refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h => P.2.1 ?_⟩
    rw [← (h2 : X.run _ = _), h]; exact LX.finish
  have lH := lt1 LH vH0
  have lG := lt1 LG vG0
  have rest : H.part (H.firstTime {D₀.enter}) 1 = G.part (G.firstTime {D₀.enter}) 1 := by
    obtain ⟨t1, -, t3⟩ := time _ vH0
    have θ1 : θ 1 = 1 := hθ.one (hθ.maps i0 |>.1.trans (hθ.maps i0).2)
    refine lift_eq g hc (part_lid LH.lid lH.1 lH.2.le le_rfl) (part_lid LG.lid lG.1 lG.2.le le_rfl) (part_inj LH.simple hi lH.1 lH.2 le_rfl)
      (part_thin LG.simple thin lG.1 lG.2 le_rfl) (N4_5B.simple_part LG.simple lG.1 lG.2 le_rfl) ?_
    rw [N14_1.after_through_simple GIs, N14_1.after_through_simple LG.simple] at last
    rw [← last]
    show _ = GI.part (GI.firstTime {read Φc D₀.enter}) 1
    rw [t3]
    conv_rhs => rw [← θ1]
    exact part_read hc mJ LH.lid hθ e lH.1 lH.2.le le_rfl (θs _ t1 _ i1 lH.2)
  have whole : ∀ {X : Curve}, X.firstTime {D₀.enter} ∈ Ico (0 : ℝ) 1 → X = (X.through {D₀.enter}).join (X.part (X.firstTime {D₀.enter}) 1) := fun {X} hX => by
    show X = (X.part 0 (X.firstTime {D₀.enter})).join _
    rw [join_adj X hX.1 hX.2.le, part_all]
  rw [whole lH, whole lG, front, rest]

end IGBlueprint.Lib.N79_1Dlv
