import Lake
open Lake DSL

package «adamant-proof» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «AdamantProof» where
  roots := #[`AdamantProof]
