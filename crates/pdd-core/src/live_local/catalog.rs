// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Built-in digest-pinned spawn container catalog for live-local proof.
//!
//! Only symbolic names listed here can be referenced via `needs.<id>.image`.
//! Arbitrary tags, unpinned digests, host mounts, privileged modes, and custom
//! container flags are never accepted from repository declarations.

/// One default TCP endpoint exposed inside a catalog service container.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CatalogPort {
    name: &'static str,
    port: u16,
}

impl CatalogPort {
    pub const fn new(name: &'static str, port: u16) -> Self {
        Self { name, port }
    }

    pub const fn name(&self) -> &'static str {
        self.name
    }

    pub const fn port(&self) -> u16 {
        self.port
    }
}

/// One default static environment variable passed to a catalog service container.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CatalogEnv {
    key: &'static str,
    value: &'static str,
}

impl CatalogEnv {
    pub const fn new(key: &'static str, value: &'static str) -> Self {
        Self { key, value }
    }

    pub const fn key(&self) -> &'static str {
        self.key
    }

    pub const fn value(&self) -> &'static str {
        self.value
    }
}

/// Immutable, digest-pinned service image specification owned by PDD.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CatalogImage {
    alias: &'static str,
    repository: &'static str,
    primary_digest: &'static str,
    accepted_digests: &'static [&'static str],
    ports: &'static [CatalogPort],
    env: &'static [CatalogEnv],
    readiness_port: u16,
}

impl CatalogImage {
    pub const fn alias(&self) -> &'static str {
        self.alias
    }

    pub const fn repository(&self) -> &'static str {
        self.repository
    }

    /// Primary digest-pinned OCI image reference (`repo@sha256:...`).
    pub fn primary_ref(&self) -> String {
        format!("{}@{}", self.repository, self.primary_digest)
    }

    /// All PDD-approved digest-pinned references for this symbolic alias.
    pub fn accepted_refs(&self) -> Vec<String> {
        self.accepted_digests
            .iter()
            .map(|digest| format!("{}@{digest}", self.repository))
            .collect()
    }

    pub const fn ports(&self) -> &'static [CatalogPort] {
        self.ports
    }

    pub const fn env(&self) -> &'static [CatalogEnv] {
        self.env
    }

    pub const fn readiness_port(&self) -> u16 {
        self.readiness_port
    }
}

const POSTGRES_DIGESTS: &[&str] = &[
    "sha256:84962f84a57fd2e6333de040999ad81cb6497e10bbf428579955fec06c5db325",
    "sha256:cc4e2396139bef278ab10859a6c70354cdf388d845381a01ca0aadce12f104c0",
];
const POSTGRES_PORTS: &[CatalogPort] = &[CatalogPort::new("postgres", 5432)];
const POSTGRES_ENV: &[CatalogEnv] = &[
    CatalogEnv::new("POSTGRES_USER", "pdd"),
    CatalogEnv::new("POSTGRES_PASSWORD", "pdd_local"),
    CatalogEnv::new("POSTGRES_DB", "pdd_test"),
];

const REDIS_DIGESTS: &[&str] =
    &["sha256:7f7d30b7fdd09467bac58198a1f166dd69789d348d4fe859cccb20e0cf287fbe"];
const REDIS_PORTS: &[CatalogPort] = &[CatalogPort::new("redis", 6379)];

const MAILPIT_DIGESTS: &[&str] =
    &["sha256:81370195cd4a0eab9604d17c2617a7525b0486f9365555253b6c5376c6350f1a"];
const MAILPIT_PORTS: &[CatalogPort] = &[
    CatalogPort::new("smtp", 1025),
    CatalogPort::new("http", 8025),
];

const LOCALSTACK_DIGESTS: &[&str] =
    &["sha256:b279c01f4cfb8f985a482e4014cabc1e2697b9d7a6c8c8db2e40f4d9f93687c7"];
const LOCALSTACK_PORTS: &[CatalogPort] = &[CatalogPort::new("http", 4566)];
const LOCALSTACK_ENV: &[CatalogEnv] = &[CatalogEnv::new("SERVICES", "s3,sqs,sns,dynamodb")];

const CATALOG_IMAGES: &[CatalogImage] = &[
    CatalogImage {
        alias: "postgres",
        repository: "postgres",
        primary_digest: POSTGRES_DIGESTS[0],
        accepted_digests: POSTGRES_DIGESTS,
        ports: POSTGRES_PORTS,
        env: POSTGRES_ENV,
        readiness_port: 5432,
    },
    CatalogImage {
        alias: "redis",
        repository: "redis",
        primary_digest: REDIS_DIGESTS[0],
        accepted_digests: REDIS_DIGESTS,
        ports: REDIS_PORTS,
        env: &[],
        readiness_port: 6379,
    },
    CatalogImage {
        alias: "mailpit",
        repository: "axllent/mailpit",
        primary_digest: MAILPIT_DIGESTS[0],
        accepted_digests: MAILPIT_DIGESTS,
        ports: MAILPIT_PORTS,
        env: &[],
        readiness_port: 8025,
    },
    CatalogImage {
        alias: "localstack",
        repository: "localstack/localstack",
        primary_digest: LOCALSTACK_DIGESTS[0],
        accepted_digests: LOCALSTACK_DIGESTS,
        ports: LOCALSTACK_PORTS,
        env: LOCALSTACK_ENV,
        readiness_port: 4566,
    },
];

/// Digest-pinned fallback sandbox runner images (for locked-container isolation
/// when native Seatbelt/bwrap cannot start).
pub const LOCKED_SANDBOX_RUNNER_REFS: &[&str] = &[
    "python@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016",
    "node@sha256:48e4b67d85f87bd551df43704e24d252f56cc5f8e9718841aace50f19948f0f9",
];

/// Look up a built-in digest-pinned catalog service by its symbolic alias.
pub fn lookup_catalog_image(alias: &str) -> Option<&'static CatalogImage> {
    CATALOG_IMAGES.iter().find(|img| img.alias == alias)
}

/// List all built-in catalog service aliases.
pub fn catalog_image_aliases() -> &'static [&'static str] {
    &["postgres", "redis", "mailpit", "localstack"]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catalog_only_exposes_digest_pinned_references() {
        for alias in catalog_image_aliases() {
            let entry = lookup_catalog_image(alias).expect("catalog alias exists");
            assert!(entry.primary_ref().contains("@sha256:"), "{alias}");
            assert!(!entry.ports().is_empty(), "{alias} has default ports");
            for pinned in entry.accepted_refs() {
                assert!(pinned.contains("@sha256:"), "{pinned}");
            }
        }
        assert!(lookup_catalog_image("postgres:17").is_none());
        assert!(lookup_catalog_image("ubuntu@sha256:deadbeef").is_none());
        assert!(lookup_catalog_image("custom/evil").is_none());
    }
}
