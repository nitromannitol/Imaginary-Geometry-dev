import IGBlueprint.Lib.N48_2FinOrd
import IGBlueprint.Lib.N48_2FinIdx
import IGBlueprint.Lib.N32_3Fin
import IGBlueprint.Lib.N34_5FinSam

/-!
# Node 48.2: the exterior and the piece determine the rays at the mark

`det_fwd`: for almost all pairs of fields with one record of the exterior of the disk and one piece up to the mark `m`, the two walls at `m`, those of the
field with exchanged colors, and the differences of the indices agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp codeStep good_ae Good)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp)
open IGBlueprint.Lib.N36_2Fin.Fie (bas ordE plc ord_read)
open IGBlueprint.Lib.N48_1Fin (Turn turn_ae)

/-- The seeds after `m`, with their order, determine the future of `m`. -/
theorem side_det {k : ℝ} {q : ℕ → ℂ} {L R L₁ R₁ : ℕ → Ray} {c c₁ : Contour} (G : Geo k q L R c) (G₁ : Geo k q L₁ R₁ c₁)
    (hD : dyadicSeeds ⊤ ⊆ range q) (m : ℕ)
    (h : ∀ a b, c.through (q m) < c.through (q a) ∧ c.through (q a) < c.through (q b) ↔
      c₁.through (q m) < c₁.through (q a) ∧ c₁.through (q a) < c₁.through (q b)) : c.side (q m) .right = c₁.side (q m) .right := by
  obtain ⟨e, e', W, F, -, -⟩ := G.world
  obtain ⟨f, f', W₁, F₁, -, -⟩ := G₁.world
  refine codeStep k e e' f f' _ W W₁ hD c _ c₁ _ F F₁ _ (mem_range_self m) .right fun u hu w hw => ?_
  obtain ⟨a, rfl⟩ := hD hu
  obtain ⟨b, rfl⟩ := hD hw
  have hr := fun n => mem_range_self (f := q) n
  show (Lt e (q m) (q a) ∧ Lt e (q a) (q b)) ↔ (Lt f (q m) (q a) ∧ Lt f (q a) (q b))
  rw [F.thru.lt _ (hr _) _ (hr _), F.thru.lt _ (hr _) _ (hr _), F₁.thru.lt _ (hr _) _ (hr _), F₁.thru.lt _ (hr _) _ (hr _)]
  exact h a b

theorem Sc.dm_open {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens} {B : Curve} {ℓ : ℂ} (S : Sc k q u L R c i m l B ℓ) :
    IsOpen (Dm l (q i) (B.byLabel ℓ)) :=
  SmallGammaGeodesics.CC.isOpen_image_conf isOpen_H S.conf_ps.1 S.conf_ps.2.injOn

section Walls
variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {z : ℂ} {L R : PlaneField → Ray} {x y : PlaneField}

theorem seq_inj {E E' : PlaneRay} (h : Nice E) (h' : Nice E') (hs : E.sequence = E'.sequence) : E = E' := N29_9Fin.sequence_inj₀ h h' hs

/-- The walls of the field with exchanged colors and those of the field determine each other. -/
theorem turn_iff (hx : Turn k z L R x) (hy : Turn k z L R y) :
    wls (L (swp k x)) (R (swp k x)) = wls (L (swp k y)) (R (swp k y)) ↔ wls (L x) (R x) = wls (L y) (R y) := by
  obtain ⟨A, B, N, hA, hB, h1, h2, -⟩ := hx.walls
  obtain ⟨A', B', N', hA', hB', h1', h2', -⟩ := hy.walls
  rw [h1, h2, h1', h2']
  constructor
  · intro h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    obtain ⟨e3, e4⟩ := N29_9Fin.sequence_inj hA hA' e2
    rw [seq_inj hB hB' e1, e3, show N = N' by omega]
  · intro h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    obtain ⟨e3, e4⟩ := N29_9Fin.sequence_inj hB hB' e2
    rw [seq_inj hA hA' e1, e3, e4]

/-- The two rays and the difference of their indices determine the walls, and conversely. -/
theorem wls_iff (hx : Good k F z L R x) (hy : Good k F z L R y) : wls (L x) (R x) = wls (L y) (R y) ↔
    rays F (π / 2) x z = rays F (π / 2) y z ∧ rays F (-π / 2) x z = rays F (-π / 2) y z ∧
      (R x).groundIndex - (L x).groundIndex = (R y).groundIndex - (L y).groundIndex := by
  have key : ∀ {h : PlaneField}, Good k F z L R h → ∃ N : ℤ, Nice (rays F (π / 2) h z) ∧ Nice (rays F (-π / 2) h z) ∧
      wls (L h) (R h) = ((rays F (π / 2) h z).sequence, ((rays F (-π / 2) h z).addIndex N).sequence) ∧
      (R h).groundIndex - (L h).groundIndex = -N := fun {h} g => by
    obtain ⟨a, ha⟩ := g.left
    obtain ⟨b, hb⟩ := g.right
    have n1 := And.intro (g.world.nL z Good.mem_z) (g.world.nR z Good.mem_z)
    refine ⟨b - a, n1.1, n1.2, ?_, ?_⟩
    · show ((L h).ground, (R h).addIndex (L h).groundIndex) = _
      rw [ha, hb, N29_7Fin.ground_sequence n1.1, N29_7Fin.groundIndex_sequence n1.1]
      refine Prod.ext rfl ?_
      show Ray.addIndex _ _ = _
      rw [PlaneTurn.sequence_addIndex (PlaneRay.addIndex _ b), PlaneTurn.addIndex_addIndex]; rfl
    · rw [ha, hb, N29_7Fin.groundIndex_sequence n1.1, N29_7Fin.groundIndex_sequence n1.2]; ring
  obtain ⟨N, h1, h2, h3, h4⟩ := key hx
  obtain ⟨N', h1', h2', h3', h4'⟩ := key hy
  rw [h3, h3', h4, h4']
  constructor
  · intro h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    obtain ⟨e3, e4⟩ := N29_9Fin.sequence_inj h2 h2' e2
    exact ⟨seq_inj h1 h1' e1, e3, by rw [e4]⟩
  · rintro ⟨e1, e2, e3⟩
    rw [e1, e2, neg_injective e3]

end Walls

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The mark `i` is visited before the target and the mark `m` is in the disk. -/
def EE (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) : Set PlaneField :=
  {h | h ∈ act (dual K) (q b) q i ∧ q m ∈ points ((lE K b q L R i h).window (q i))}

/-- **The piece of the reversed curve up to the mark `m`.** -/
def AA (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : Curve :=
  (cB K G b q L R i h).byLabel (lb (lE K b q L R i h) (q i) (q m))

theorem lE_eq {b i : ℕ} {x y : PlaneField} (h : wal L R i x = wal L R i y) : lE K b q L R i x = lE K b q L R i y := by
  show diskAt _ _ _ _ = diskAt _ _ _ _; rw [h]

namespace Env
variable (E : Env K G F q L R)
include E

theorem fine_ae (b : ℕ) :
    ∀ᵐ h ∂plaw (sd (dual K)), ∃ e, Fine (dual K) (q b) q (L · h) (R · h) (ctr (dual K) h) e :=
  (E.base b).geo.mono fun _ hg => chainStep_of_grow growStep _ _ _ _ _ _ E.flow (E.base b).sites hg

theorem good (a : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), Good (dual K) F (q a) (L a) (R a) h :=
  good_ae E.flow E.ver ((E.base a).left a).2 ((E.base a).right a).2

theorem turn (a : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), Turn (dual K) (q a) (L a) (R a) h :=
  turn_ae E.flow ((E.base a).left a).2 ((E.base a).right a).2

/-- **The exterior and the piece determine the rays at the mark.** -/
theorem det_fwd (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (b i m : ℕ) : ∃ D : Set PlaneField, (∀ᵐ h ∂plaw (sd (dual K)), h ∈ D) ∧
    ∀ x ∈ D, ∀ y ∈ D, x ∈ EE K b q L R i m → y ∈ EE K b q L R i m →
      bas (dual K) (q b) q L R i x = bas (dual K) (q b) q L R i y → AA K G b q L R i m x = AA K G b q L R i m y →
        wal L R m x = wal L R m y ∧ wal L R m (swp (dual K) x) = wal L R m (swp (dual K) y) ∧
        (L m x).groundIndex - (L i x).groundIndex = (L m y).groundIndex - (L i y).groundIndex ∧
        (R m x).groundIndex - (L i x).groundIndex = (R m y).groundIndex - (L i y).groundIndex := by
  have B := E.base b
  have hbd : ∀ {p : PlaneField → Prop}, (∀ᵐ h ∂lawAt (dual K) (q b) q i, p h) → ∀ᵐ h ∂plaw (sd (dual K)), h ∈ act (dual K) (q b) q i → p h := fun {p} hp =>
    ae_imp_of_ae_restrict hp
  choose f hf hfe using fun a a' => (ord_read B E.ver (E.fine_ae b) i (hq a) (hq a')).2
  have o1 := hbd (ae_all_iff.2 fun a => ae_all_iff.2 fun a' => hfe a a')
  obtain ⟨D₁, d1, d2⟩ := idx_ae B E.ver i m
  have o2 := hbd (E.sc_ae b i)
  have o3 := hbd (E.tw_ae b i)
  have o4 : ∀ᵐ h ∂plaw (sd (dual K)), Geo (dual K) q (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) := by
    have o1 := B.geo
    rw [← N36_2Fin.law_swp E.flow] at o1
    exact ae_of_ae_map (N36_2Fin.measurable_swp E.flow).aemeasurable o1
  refine ⟨{h | h ∈ D₁ ∧ (h ∈ act (dual K) (q b) q i → ∀ a a', decide (h ∈ ordE (dual K) (q b) q L R i (q a) (q a')) =
        f a a' (wal L R i h, pst (dual K) q i h, off (dual K) (q b) q L R i h)) ∧
      (h ∈ act (dual K) (q b) q i → ∀ m, q m ∈ points ((lE K b q L R i h).window (q i)) →
        Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m))) ∧
      Good (dual K) F (q i) (L i) (R i) h ∧ Good (dual K) F (q m) (L m) (R m) h ∧ Turn (dual K) (q m) (L m) (R m) h ∧
      Geo (dual K) q (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) ∧
      (h ∈ act (dual K) (q b) q i → ∀ m, q m ∈ points ((lE K b q L R i h).window (q i)) →
        ∃ l : Lens, l.atWalls (dual K) (wls (L m (swp (dual K) h)) (R m (swp (dual K) h))) .right)}, ?_, ?_⟩
  · filter_upwards [d1, o1, o2, E.good i, E.good m, E.turn m, o4, o3] with h a1 a2 a3 a4 a5 a6 a7 a8
    refine ⟨a1, fun h0 a a' => (a2 h0 a a').symm, fun h0 => (a3 h0).2, a4, a5, a6, a7, fun h0 m hm => ?_⟩
    have S := (a3 h0).2 m hm
    obtain ⟨p, hp⟩ : (Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h)).Nonempty := ⟨_, _, I_H, rfl⟩
    have ho : IsOpen (Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h)) := S.dm_open
    obtain ⟨a, h1⟩ := B.sites.dense.1.exists_mem_open ho ⟨p, hp⟩
    exact ⟨_, ((a8 h0).2 m hm a h1).2.fit'.1⟩
  · rintro x ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ y ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ ⟨hx, hxm⟩ ⟨hy, hym⟩ hY hA
    have hw : wal L R i x = wal L R i y := congrArg Prod.fst hY
    have hl := lE_eq (K := K) (b := b) (q := q) hw
    have S := x3 hx m hxm
    have S₁ := y3 hy m hym
    unfold AA at hA
    rw [← hl] at S₁ hA hym
    have hc : (ctr (dual K) x).side (q m) .right = (ctr (dual K) y).side (q m) .right := by
      refine side_det S.geo S₁.geo B.sites.dy m (order_eq S S₁ hA (j := b) ?_ fun a a' ha ha' => ?_)
      · exact (N34_5Fin.mark_lens B.sites S.geo hx).2
      · have h1 := (x2 hx a a').trans ((congrArg (f a a') hY).trans (y2 hy a a').symm)
        have h2 : x ∈ ordE (dual K) (q b) q L R i (q a) (q a') ↔ y ∈ ordE (dual K) (q b) q L R i (q a) (q a') := by
          simpa using h1
        have p1 : x ∈ plc (dual K) (q b) q L R i (q a) (q a') := ⟨hx, ha, ha'.imp id (congrArg q)⟩
        have p2 : y ∈ plc (dual K) (q b) q L R i (q a) (q a') := by
          refine ⟨hy, ?_, ha'.imp (fun h => ?_) (congrArg q)⟩
          · show q a ∉ points ((lE K b q L R i y).window (q i)); rwa [← hl]
          · show q a' ∉ points ((lE K b q L R i y).window (q i)); rwa [← hl]
        exact ⟨fun h => (h2.1 ⟨h, p1⟩).1, fun h => (h2.2 ⟨h, p2⟩).1⟩
    have hs : (ctr (dual K) (swp (dual K) x)).side (q m) .left = (ctr (dual K) (swp (dual K) y)).side (q m) .left := by
      rw [x6.right, y6.right] at hc
      have := congrArg Curve.rev hc
      rwa [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at this
    have w1 : wls (L m (swp (dual K) y)) (R m (swp (dual K) y)) = wls (L m (swp (dual K) x)) (R m (swp (dual K) x)) :=
      same_wls B.sites.dy x7 y7 m hs (x8 hx m hxm) (y8 hy m (hl ▸ hym))
    have w2 := (turn_iff x6 y6).1 w1.symm
    obtain ⟨r1, r2, r3⟩ := (wls_iff x5 y5).1 w2
    obtain ⟨s1, s2, s3⟩ := (wls_iff x4 y4).1 hw
    have e1 := d2 x x1 y y1 s1 r1
    exact ⟨w2, w1.symm, e1, by omega⟩

end Env
end IGBlueprint.Lib.N48_2Fin
