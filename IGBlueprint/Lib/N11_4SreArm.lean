import IGBlueprint.Lib.N11_4SreOrd
import IGBlueprint.Lib.N11_4SrlCom
import IGBlueprint.Lib.N11_4AwtTip

/-! # Node 11.4, the order for the gate `0`: from the launch point to the goal over the set `C`

Coordinates of the shields; `W` is the wall, `F` runs along the middle from the end, `π` is the path so far, `R` the domain.
`far_join`: points of the domain beyond `-10L` are joined in it beyond `-6L`, nearly (Janiszewski: the middle comes there once).
`spine`: with an arm in `C` from the launch point to a point beyond `-10L` the launch point is joined to all accesses beyond `-10L`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sre
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sdj (oth)
open IGBlueprint.Lib.N11_4Srl (not_two)
open IGBlueprint.Lib.N11_4Rfl (closure_near_sub)
open IGBlueprint.Lib.N11_4Rdn (near_mono)

local notation "I" => unitInterval

/-- The walls of the domain, in the coordinates of the shields. -/
structure Walls (e : End) (L : ℝ) (R : Region) (W P : Set Sph) (F : ℝ → Sph) : Prop where
  pos : 0 < L
  region : IsComp (half \ (W ∪ F '' I ∪ P)) R
  wc : IsClosed W
  line : ∀ p ∈ W, p ∈ e.near (-(20 * L)) → p ∉ half
  path : P ⊆ e.near (-(5 * L))
  cont : ContinuousOn F I
  start : F 0 ∉ half
  tip : F 0 ∈ e.near (-(9 * L))
  fin : F 1 ∉ e.near (-(9 * L))
  late : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → F u ∉ e.near (-(9 * L)) → F v ∉ e.near (-(6 * L))

variable {e : End} {L : ℝ} {R : Region} {W P C : Set Sph} {F : ℝ → Sph}

theorem far_join (H : Walls e L R W P F) {δ : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) {p q : Sph} (hp : p ∈ R) (hq : q ∈ R) (hp' : p ∈ (oth e).near (10 * L))
    (hq' : q ∈ (oth e).near (10 * L)) : ∃ E ⊆ R, IsPreconnected E ∧ p ∈ E ∧ q ∈ E ∧ ∀ z ∈ E, z ∉ e.near (-(6 * L) + δ) := by
  have hL := H.pos
  have cr := H.cont
  have hRs := N11_4Ssn.comp_sub H.region
  obtain ⟨u₀, hu, a1, a2, a3⟩ := N11_4Avt.first_exit zero_le_one cr (N12_2Fin.near_open e (-(9 * L))) H.tip H.fin
  have hu' : u₀ ∈ I := ⟨hu.1.le, hu.2⟩
  have hh : IsClosed (halfᶜ : Set Sph) := N15_3Acc.isClosed_compl_half
  have Xc : IsClosed (F '' I) := (isCompact_Icc.image_of_continuousOn cr).isClosed
  set Q : Set Sph := F '' Icc 0 u₀ with hQ
  have Qc : IsClosed Q := (isCompact_Icc.image_of_continuousOn (cr.mono (Icc_subset_Icc_right hu.2))).isClosed
  have QX : Q ⊆ F '' I := image_mono (Icc_subset_Icc_right hu.2)
  have Qn : ∀ z ∈ Q, z ∈ e.near (-(10 * L)) := by
    rintro _ ⟨u, hu1, rfl⟩
    refine closure_near_sub (show -(10 * L) < -(9 * L) by linarith) ?_
    rcases hu1.2.eq_or_lt with rfl | h
    · exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact a2 v hv) a3
    · exact subset_closure (a2 u ⟨hu1.1, h⟩)
  have cn : closure (e.near (-(6 * L) + δ)) ⊆ e.near (-(6 * L)) := closure_near_sub (by linarith)
  set A : Set Sph := halfᶜ ∪ closure (e.near (-(6 * L) + δ)) ∪ Q with hA
  set B : Set Sph := halfᶜ ∪ (W ∪ F '' I) with hB
  have hAB : A ∩ B = halfᶜ ∪ Q := by
    apply Subset.antisymm
    · rintro z ⟨(h | h) | h, k⟩
      · exact Or.inl h
      · rcases k with k | k | ⟨u, hu1, rfl⟩
        · exact Or.inl k
        · exact Or.inl (H.line z k (near_mono (by linarith) (cn h)))
        · by_cases h1 : u ≤ u₀
          · exact Or.inr ⟨u, ⟨hu1.1, h1⟩, rfl⟩
          · exact absurd (cn h) (H.late u₀ hu' u hu1 (not_le.1 h1).le a1)
      · exact Or.inr h
    · rintro z (h | h)
      · exact ⟨Or.inl (Or.inl h), Or.inl h⟩
      · exact ⟨Or.inr h, Or.inr (Or.inr (QX h))⟩
  have cAB : IsPreconnected (A ∩ B) := by
    rw [hAB]
    exact N15_3Acc.isConnected_compl_half.isPreconnected.union (F 0) H.start ⟨0, ⟨le_rfl, hu.1.le⟩, rfl⟩
      (isPreconnected_Icc.image _ (cr.mono (Icc_subset_Icc_right hu.2)))
  have cS : IsPreconnected (half ∩ (oth e).near (10 * L)) := by
    have h := N11_4Avt.half_disc (oth e) (-(10 * L))
    rwa [neg_neg] at h
  obtain ⟨E, e1, e2, e3, e4⟩ := N11_4Rba.jan_join ((hh.union isClosed_closure).union Qc) (hh.union (H.wc.union Xc)) cAB cS (N11_4Ssn.comp_conn H.region)
    (by
      rw [disjoint_left]
      rintro z ⟨z1, z2⟩ ((k | k) | k)
      · exact k z1
      · exact not_two (by linarith) (near_mono (show -(10 * L) ≤ -(6 * L) by linarith) (cn k)) z2
      · exact not_two (by linarith) (Qn z k) z2)
    (by
      rw [disjoint_left]
      rintro z z1 (k | k)
      · exact k (hRs z1).1
      · exact (hRs z1).2 (Or.inl k)) ⟨(hRs hp).1, hp'⟩ ⟨(hRs hq).1, hq'⟩ hp hq
  have hE : ∀ z ∈ E, z ∉ A ∧ z ∉ B := fun z hz => ⟨fun k => disjoint_left.1 e4 hz (Or.inl k), fun k => disjoint_left.1 e4 hz (Or.inr k)⟩
  refine ⟨E, N11_4Ssn.comp_max H.region e1 (fun z hz => ?_) ⟨p, e2, hp⟩, e1, e2, e3, fun z hz k => (hE z hz).1 (Or.inl (Or.inr (subset_closure k)))⟩
  refine ⟨by_contra fun k => (hE z hz).2 (Or.inl k), ?_⟩
  rintro (k | k)
  · exact (hE z hz).2 (Or.inr k)
  · exact (hE z hz).1 (Or.inl (Or.inr (subset_closure (near_mono (by linarith) (H.path k)))))

/-- An open set around the far part of the closed half plane holds a little more. -/
theorem far_room (hL : 0 < L) {O : Set Sph} (hO : IsOpen O) (h : closure half \ e.near (-(6 * L)) ⊆ O) :
    ∃ δ, 0 < δ ∧ δ ≤ L ∧ closure half \ e.near (-(6 * L) + δ) ⊆ O := by
  have hK : IsCompact (closure (half : Set Sph) \ O) := isClosed_closure.isCompact.diff hO
  have pn : ∀ n : ℕ, 0 < L / (n + 1) := fun n => by positivity
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n : ℕ => e.near (-(6 * L) + L / (n + 1))) (fun n => N12_2Fin.near_open _ _) (fun z hz => by
    have h1 : z ∈ e.near (-(6 * L)) := by_contra fun k => hz.2 (h ⟨hz.1, k⟩)
    rcases N12_2Fin.near_iff.1 h1 with k | ⟨k1, k2, k3⟩
    · exact mem_iUnion.2 ⟨0, N12_2Fin.near_iff.2 (Or.inl k)⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (L / (e.sign * level z - -(6 * L)))
      refine mem_iUnion.2 ⟨n, N12_2Fin.near_iff.2 (Or.inr ⟨k1, k2, ?_⟩)⟩
      have h2 : 0 < e.sign * level z - -(6 * L) := by linarith
      have h3 : (0 : ℝ) < n + 1 := by positivity
      rw [div_lt_iff₀ h2] at hn
      have : L / (n + 1) < e.sign * level z - -(6 * L) := by rw [div_lt_iff₀ h3]; nlinarith
      linarith) (directed_of_isDirected_le fun a b hab => near_mono (by
        have : L / ((b : ℝ) + 1) ≤ L / (a + 1) := by gcongr
        linarith))
  refine ⟨L / (n + 1), pn n, div_le_self hL.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]), fun z hz => ?_⟩
  by_contra k
  exact hz.2 (hn ⟨hz.1, k⟩)

/-- **From the launch point to the accesses beyond `-10L`.** -/
theorem spine {f : SphereMap} {π : Curve} (H : Walls e L R W π.trace F) (hf : Extended f half R) (hC : IsClosed C)
    (far : closure half \ e.near (-(6 * L)) ⊆ C) (hπ : π.Simple) (h0 : f (pt 0) = π.finish) (hp0 : π.finish ≠ pole)
    (nb : ∃ Ω, IsOpen Ω ∧ π.finish ∈ Ω ∧ Ω ⊆ C ∩ half ∧ Disjoint Ω (W ∪ F '' I))
    (arm : ∀ O, IsOpen O → C ⊆ O → ∃ M, IsPreconnected M ∧ M ⊆ O ∩ (half \ (W ∪ F '' I ∪ π.trace)) ∧ π.finish ∈ closure M ∧ ∃ p ∈ M, p ∈ (oth e).near (10 * L))
    {B : Set Sph} (hB : B ⊆ closure half) (hfB : ∀ b ∈ B, f b ∈ (oth e).near (10 * L)) :
    ∃ D, IsPreconnected D ∧ D ⊆ closure half ∧ f '' D ⊆ C ∧ pt 0 ∈ D ∧ B ⊆ D := by
  have hL := H.pos
  have hRs := N11_4Ssn.comp_sub H.region
  have hR : R ⊆ half := fun p hp => (hRs hp).1
  have mR : ∀ u ∈ half, f u ∈ R := fun u hu => hf.1.2.2.1.mapsTo hu
  have z0 : (pt 0 : Sph) ∈ closure half := N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_mem 0
  obtain ⟨Ω, o1, o2, o3, o4⟩ := nb
  have inC : ∀ p ∈ closure half, p ∈ (oth e).near (10 * L) → p ∈ C := fun p h1 h2 => far ⟨h1, fun k => not_two (by linarith) k h2⟩
  have clR : ∀ b ∈ closure half, f b ∈ closure half := fun b hb =>
    closure_mono hR (((hf.2 b hb).mono subset_closure).mem_closure hb hf.1.2.2.1.mapsTo)
  refine chase hf hR hC z0 (h0 ▸ (o3 o2).1) hB (fun b hb => inC _ (clR b (hB hb)) (hfB b hb)) fun b hb O oO CO U hU V hV => ?_
  obtain ⟨δ, d1, d2, d3⟩ := far_room hL oO (far.trans CO)
  -- near the launch point
  have crπ := N11_3Fin.run_cont π
  have m : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have im : (fun u => π.run (1 - u)) '' Icc 0 1 = π.trace := by
    ext p; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨1 - u, m u hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨1 - u, m u hu, by simp⟩
  have c0 : π.run (1 - 0) = π.finish := by rw [sub_zero]; rfl
  obtain ⟨O', w1, w2⟩ := N11_4Awt.tip_local (c := fun u => π.run (1 - u)) (crπ.comp (by fun_prop) m)
    (fun u hu v hv h => by have := hπ (m u hu) (m v hv) h; linarith) (z₀ := value π.finish) (c0.trans (N17_2Chart.pt_value hp0).symm) o1 (by show π.run (1 - 0) ∈ Ω; rw [c0]; exact o2)
  have w1 : O' ∈ 𝓝 π.finish := c0 ▸ w1
  rw [im] at w2
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ : ((U ∩ f ⁻¹' O') ∩ half).Nonempty := by
    have := N11_4Sqn.ne_bot z0
    have h1 : f ⁻¹' O' ∈ 𝓝[half] pt 0 := ((hf.2 _ z0).mono subset_closure).tendsto (h0 ▸ w1)
    exact Filter.nonempty_of_mem (inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hU) h1) self_mem_nhdsWithin)
  obtain ⟨M, m1, m2, m3, p, p1, p2⟩ := arm O oO CO
  obtain ⟨q, q1, q2⟩ := mem_closure_iff_nhds.1 m3 O' w1
  obtain ⟨E, e1, e2, e3, e4, e5⟩ := w2 (f u) u2 q q1 (fun k => (hRs (mR u u3)).2 (Or.inr k)) fun k => (m2 q2).2.2 (Or.inr k)
  have ER : E ⊆ R := N11_4Ssn.comp_max H.region e1 (fun z hz => ⟨(o3 (e4 hz)).2, fun k => k.elim (disjoint_left.1 o4 (e4 hz)) (disjoint_left.1 e5 hz)⟩)
    ⟨_, e2, mR u u3⟩
  have MR : M ⊆ R := N11_4Ssn.comp_max H.region m1 (fun z hz => (m2 hz).2) ⟨q, q2, ER e3⟩
  -- near the access
  obtain ⟨w, ⟨w3, w4⟩, w5⟩ : ((V ∩ f ⁻¹' (oth e).near (10 * L)) ∩ half).Nonempty := by
    have := N11_4Sqn.ne_bot (hB hb)
    have h1 : f ⁻¹' (oth e).near (10 * L) ∈ 𝓝[half] b := ((hf.2 _ (hB hb)).mono subset_closure).tendsto ((N12_2Fin.near_open _ _).mem_nhds (hfB b hb))
    exact Filter.nonempty_of_mem (inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hV) h1) self_mem_nhdsWithin)
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := far_join H d1 d2 (MR p1) (mR w w5) p2 w4
  refine ⟨u, ⟨u1, u3⟩, w, ⟨w3, w5⟩, E ∪ M ∪ G, union_subset (union_subset (fun z hz => ⟨CO (o3 (e4 hz)).1, ER hz⟩) fun z hz => ⟨(m2 hz).1, MR hz⟩)
    fun z hz => ⟨d3 ⟨subset_closure (hR (g1 hz)), g5 z hz⟩, g1 hz⟩, (e1.union q e3 q2 m1).union p (Or.inr p1) g3 g2, Or.inl (Or.inl e2), Or.inr g4⟩

end IGBlueprint.Lib.N11_4Sre
